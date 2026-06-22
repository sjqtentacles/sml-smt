(* smt.sml - implementation of the SMT signature.

   Lazy DPLL(T): the formula's Boolean structure is Tseitin-encoded to CNF and
   handed to the vendored `Sat` DPLL solver; each propositional model is checked
   for theory consistency (EUF by congruence closure, LRA by Fourier-Motzkin);
   a T-inconsistent model is excluded by a blocking clause and the SAT solver is
   queried again. *)

structure Smt :> SMT =
struct
  structure S = Sat

  datatype term = Const of string | Fn of string * term list
  type linear = (string * int) list * int
  datatype atom = Eq of term * term | Le of linear | Lt of linear
  datatype formula =
      Atom of atom
    | Not of formula
    | And of formula * formula
    | Or  of formula * formula
    | Imp of formula * formula
    | Iff of formula * formula
    | TrueF
    | FalseF
  datatype result = SAT | UNSAT

  (* ---------- linear helpers (int coefficients) ---------- *)

  fun normLin (coeffs, k) =
    let
      fun ins (x, c) [] = [(x, c)]
        | ins (x, c) ((y, d) :: rest) =
            (case String.compare (x, y) of
               LESS => (x, c) :: (y, d) :: rest
             | EQUAL => if c + d = 0 then rest else (y, c + d) :: rest
             | GREATER => (y, d) :: ins (x, c) rest)
      val merged =
        List.foldl (fn ((x, c), acc) => if c = 0 then acc else ins (x, c) acc) [] coeffs
    in
      (merged, k)
    end

  fun negLin (coeffs, k) = (List.map (fn (x, c) => (x, ~c)) coeffs, ~k)
  fun constLin k = ([], k)
  fun varLin x = ([(x, 1)], 0)

  fun le l = Atom (Le (normLin l))
  fun lt l = Atom (Lt (normLin l))
  fun ge l = Atom (Le (normLin (negLin l)))
  fun gt l = Atom (Lt (normLin (negLin l)))
  fun eqZero l = And (le l, ge l)

  (* ---------- keys for dedup ---------- *)

  fun termKey (Const s) = "c:" ^ s
    | termKey (Fn (f, args)) =
        "f:" ^ f ^ "[" ^ String.concatWith "," (List.map termKey args) ^ "]"

  fun linKey (coeffs, k) =
    String.concatWith "+" (List.map (fn (x, c) => Int.toString c ^ "*" ^ x) coeffs)
    ^ "|" ^ Int.toString k

  fun atomKey (Eq (a, b)) =
        let val ka = termKey a and kb = termKey b
        in if ka <= kb then "EQ:" ^ ka ^ "=" ^ kb else "EQ:" ^ kb ^ "=" ^ ka end
    | atomKey (Le l) = "LE:" ^ linKey (normLin l)
    | atomKey (Lt l) = "LT:" ^ linKey (normLin l)

  (* ---------- EUF: congruence closure ---------- *)

  fun eufConsistent eqs diseqs =
    let
      fun addTerm t acc =
        let val acc = if List.exists (fn u => termKey u = termKey t) acc then acc else acc @ [t]
        in case t of Const _ => acc | Fn (_, args) => List.foldl (fn (a, ac) => addTerm a ac) acc args
        end
      val allTerms = List.foldl (fn ((a, b), ac) => addTerm b (addTerm a ac)) [] (eqs @ diseqs)
      val n = List.length allTerms
    in
      if n = 0 then true
      else
        let
          val tv = Vector.fromList allTerms
          fun idOf t =
            let val k = termKey t
                fun go i = if i >= n then ~1
                           else if termKey (Vector.sub (tv, i)) = k then i else go (i + 1)
            in go 0 end
          val parent = Array.tabulate (n, fn i => i)
          fun find i =
            let val p = Array.sub (parent, i)
            in if p = i then i else let val r = find p in Array.update (parent, i, r); r end end
          fun union a b =
            let val ra = find a and rb = find b
            in if ra = rb then () else Array.update (parent, ra, rb) end
          val () = List.app (fn (a, b) => union (idOf a) (idOf b)) eqs
          val apps =
            List.mapPartial
              (fn t => case t of Fn (f, args) => SOME (idOf t, f, List.map idOf args) | _ => NONE)
              allTerms
          fun closure () =
            let
              val changed = ref false
              val () =
                List.app (fn (i, f, ai) =>
                  List.app (fn (j, g, aj) =>
                    if i <> j andalso f = g andalso length ai = length aj
                       andalso ListPair.all (fn (x, y) => find x = find y) (ai, aj)
                       andalso find i <> find j
                    then (union i j; changed := true)
                    else ()) apps) apps
            in if !changed then closure () else () end
          val () = closure ()
        in
          List.all (fn (a, b) => find (idOf a) <> find (idOf b)) diseqs
        end
    end

  (* ---------- LRA: Fourier-Motzkin over the rationals ---------- *)

  fun lraFeasible constraints =
    let
      val z = IntInf.fromInt 0
      fun normII coeffs =
        let
          fun ins (x, c) [] = [(x, c)]
            | ins (x, c) ((y, d) :: rest) =
                (case String.compare (x, y) of
                   LESS => (x, c) :: (y, d) :: rest
                 | EQUAL => if IntInf.+ (c, d) = z then rest else (y, IntInf.+ (c, d)) :: rest
                 | GREATER => (y, d) :: ins (x, c) rest)
        in
          List.foldl (fn ((x, c), acc) => if c = z then acc else ins (x, c) acc) [] coeffs
        end
      fun toII (coeffs, k) =
        (normII (List.map (fn (x, c) => (x, IntInf.fromInt c)) coeffs), IntInf.fromInt k)
      (* a constraint: (coeffs, k, strict)  meaning  sum + k (< if strict else <=) 0 *)
      val cons0 = List.map (fn (lin, strict) => let val (cs, k) = toII lin in (cs, k, strict) end) constraints
      fun getc x cs = case List.find (fn (y, _) => y = x) cs of SOME (_, c) => c | NONE => z
      fun scale m cs = List.map (fn (x, c) => (x, IntInf.* (m, c))) cs
      val allVars =
        List.foldl (fn ((cs, _, _), acc) =>
          List.foldl (fn ((x, _), a) => if List.exists (fn y => y = x) a then a else x :: a) acc cs)
          [] cons0
      fun combine x (csp, kp, sp) (csn, kn, sn) =
        let
          val cp = getc x csp     (* > 0 *)
          val cn = getc x csn     (* < 0 *)
          val mp = IntInf.~ cn    (* > 0 *)
          val mn = cp             (* > 0 *)
          val cs = normII (scale mp csp @ scale mn csn)
          val k = IntInf.+ (IntInf.* (mp, kp), IntInf.* (mn, kn))
        in
          (cs, k, sp orelse sn)
        end
      fun elim cons x =
        let
          val pos = List.filter (fn (cs, _, _) => IntInf.> (getc x cs, z)) cons
          val neg = List.filter (fn (cs, _, _) => IntInf.< (getc x cs, z)) cons
          val zero = List.filter (fn (cs, _, _) => getc x cs = z) cons
          val combos = List.concat (List.map (fn p => List.map (fn nq => combine x p nq) neg) pos)
        in
          zero @ combos
        end
      val finalCons = List.foldl (fn (x, cons) => elim cons x) cons0 allVars
    in
      List.all (fn (_, k, strict) => if strict then IntInf.< (k, z) else IntInf.<= (k, z)) finalCons
    end

  (* ---------- atom collection + Tseitin CNF ---------- *)

  fun collectAtoms f =
    let
      fun go f acc =
        case f of
          Atom a => if List.exists (fn (k, _) => k = atomKey a) acc then acc else acc @ [(atomKey a, a)]
        | Not g => go g acc
        | And (g, h) => go h (go g acc)
        | Or (g, h) => go h (go g acc)
        | Imp (g, h) => go h (go g acc)
        | Iff (g, h) => go h (go g acc)
        | TrueF => acc
        | FalseF => acc
    in
      go f []
    end

  fun tseitin f atomId nAtoms =
    let
      val next = ref (nAtoms + 1)
      fun fresh () = let val v = !next in next := v + 1; v end
      val clauses = ref ([] : int list list)
      fun add c = clauses := c :: !clauses
      val trueVar = fresh ()
      val () = add [trueVar]
      fun enc TrueF = trueVar
        | enc FalseF = ~trueVar
        | enc (Atom a) = atomId a
        | enc (Not g) = ~ (enc g)
        | enc (And (g, h)) =
            let val a = enc g and b = enc h val v = fresh ()
            in add [~v, a]; add [~v, b]; add [~a, ~b, v]; v end
        | enc (Or (g, h)) =
            let val a = enc g and b = enc h val v = fresh ()
            in add [v, ~a]; add [v, ~b]; add [~v, a, b]; v end
        | enc (Imp (g, h)) = enc (Or (Not g, h))
        | enc (Iff (g, h)) = enc (And (Imp (g, h), Imp (h, g)))
      val top = enc f
      val () = add [top]
    in
      List.rev (!clauses)
    end

  (* ---------- the lazy DPLL(T) loop ---------- *)

  fun solveCount f =
    let
      val atoms = collectAtoms f
      val n = List.length atoms
      val av = Vector.fromList atoms
      fun atomId a =
        let val k = atomKey a
            fun go i = if i >= n then raise Fail "atomId"
                       else if #1 (Vector.sub (av, i)) = k then i + 1 else go (i + 1)
        in go 0 end
      val baseClauses = tseitin f atomId n
      fun truth model id =
        case List.find (fn (v, _) => v = id) model of SOME (_, b) => b | NONE => true
      fun theoryCheck model =
        let
          val lits =
            List.tabulate (n, fn i => let val (_, a) = Vector.sub (av, i) in (i + 1, a, truth model (i + 1)) end)
          val eufEqs = List.mapPartial (fn (_, Eq (a, b), true) => SOME (a, b) | _ => NONE) lits
          val eufDiseqs = List.mapPartial (fn (_, Eq (a, b), false) => SOME (a, b) | _ => NONE) lits
          val lraCons =
            List.mapPartial
              (fn (_, Le l, b) => SOME (if b then (l, false) else (negLin l, true))
                | (_, Lt l, b) => SOME (if b then (l, true) else (negLin l, false))
                | _ => NONE) lits
          fun block keep =
            List.map (fn (id, _, b) => if b then ~id else id)
                     (List.filter keep lits)
          fun isEq (_, Eq _, _) = true | isEq _ = false
          fun isArith (_, Eq _, _) = false | isArith _ = true
        in
          if not (eufConsistent eufEqs eufDiseqs) then SOME (block isEq)
          else if not (lraFeasible lraCons) then SOME (block isArith)
          else NONE
        end
      fun loop clauses round =
        case S.solve clauses of
          NONE => (UNSAT, round)
        | SOME model =>
            (case theoryCheck model of
               NONE => (SAT, round)
             | SOME blk => loop (blk :: clauses) (round + 1))
    in
      loop baseClauses 1
    end

  fun solve f = #1 (solveCount f)
  fun isSat f = (solve f = SAT)
  fun rounds f = #2 (solveCount f)
end
