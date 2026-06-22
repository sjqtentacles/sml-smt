(* Tests for sml-smt: lazy DPLL(T) over the vendored SAT core, with EUF
   (congruence closure) and LRA (Fourier-Motzkin) theories.

   Reference vectors:
     - classic EUF unsat cores (transitivity + congruence vs a disequality);
     - LRA infeasible/feasible linear systems, including a rational-only model;
     - Boolean structure exercised through the SAT engine;
     - the lazy refinement loop (a Boolean model refuted by the theory). *)

structure Tests =
struct
  open Harness
  structure M = Smt

  val a = M.Const "a" and b = M.Const "b" and c = M.Const "c" and d = M.Const "d"
  fun f x = M.Fn ("f", [x])
  fun g2 x y = M.Fn ("g", [x, y])
  fun eq x y = M.Atom (M.Eq (x, y))
  fun ne x y = M.Not (eq x y)

  fun sat f = (M.solve f = M.SAT)
  fun unsat f = (M.solve f = M.UNSAT)

  (* linear forms as (coeffs, const) *)
  fun lx s = M.varLin s
  fun lin coeffs k = (coeffs, k)

  fun runAll () =
    let
      val () = section "EUF congruence closure (direct)"
      val () = checkBool "a=b, b=c, f(a)<>f(c) inconsistent"
                 (false, M.eufConsistent [(a, b), (b, c)] [(f a, f c)])
      val () = checkBool "a=b alone consistent with c<>d"
                 (true, M.eufConsistent [(a, b)] [(c, d)])
      val () = checkBool "a=b => f(a)=f(b) (diseq fails)"
                 (false, M.eufConsistent [(a, b)] [(f a, f b)])
      val () = checkBool "congruence over 2-ary g"
                 (false, M.eufConsistent [(a, b), (c, d)] [(g2 a c, g2 b d)])
      val () = checkBool "no forced equality -> consistent"
                 (true, M.eufConsistent [(a, b), (c, d)] [(a, c)])
      val () = checkBool "reflexive diseq is inconsistent"
                 (false, M.eufConsistent [] [(a, a)])

      val () = section "EUF through the solver"
      val () = checkBool "a=b & b=c & f(a)<>f(c) UNSAT"
                 (true, unsat (M.And (eq a b, M.And (eq b c, ne (f a) (f c)))))
      val () = checkBool "a=b & f(a)=c & f(b)<>c UNSAT"
                 (true, unsat (M.And (eq a b, M.And (eq (f a) c, ne (f b) c))))
      val () = checkBool "a=b & f(a)=f(c) SAT"
                 (true, sat (M.And (eq a b, eq (f a) (f c))))
      val () = checkBool "disjunction: (a=b | c=d) & a<>b SAT (take c=d)"
                 (true, sat (M.And (M.Or (eq a b, eq c d), ne a b)))
      val () = checkBool "(a=b | a=c) & a<>b & a<>c UNSAT"
                 (true, unsat (M.And (M.Or (eq a b, eq a c), M.And (ne a b, ne a c))))

      val () = section "LRA Fourier-Motzkin (direct)"
      (* x+y<=2, x>=2, y>=1  ->  infeasible *)
      val () = checkBool "x+y<=2 & x>=2 & y>=1 infeasible"
                 (false, M.lraFeasible
                    [ (lin [("x", 1), ("y", 1)] (~2), false)
                    , (lin [("x", ~1)] 2, false)
                    , (lin [("y", ~1)] 1, false) ])
      val () = checkBool "x>=0 & y>=0 & x+y<=10 feasible"
                 (true, M.lraFeasible
                    [ (lin [("x", ~1)] 0, false)
                    , (lin [("y", ~1)] 0, false)
                    , (lin [("x", 1), ("y", 1)] (~10), false) ])
      val () = checkBool "0<x & x<1 feasible over rationals"
                 (true, M.lraFeasible
                    [ (lin [("x", ~1)] 0, true)     (* -x < 0  i.e. x>0 *)
                    , (lin [("x", 1)] (~1), true) ]) (* x-1 < 0 i.e. x<1 *)
      val () = checkBool "x<0 & x>0 strict infeasible"
                 (false, M.lraFeasible
                    [ (lin [("x", 1)] 0, true), (lin [("x", ~1)] 0, true) ])
      val () = checkBool "x<=0 & x>=0 (non-strict) feasible"
                 (true, M.lraFeasible
                    [ (lin [("x", 1)] 0, false), (lin [("x", ~1)] 0, false) ])

      val () = section "LRA through the solver"
      (* x>=2 and x+y<=2 and y>=1 *)
      val () = checkBool "x>=2 & x+y<=2 & y>=1 UNSAT"
                 (true, unsat (M.And (M.ge (lin [("x", 1)] (~2)),
                                       M.And (M.le (lin [("x", 1), ("y", 1)] (~2)),
                                              M.ge (lin [("y", 1)] (~1))))))
      val () = checkBool "x>=0 & y>=0 & x+y<=10 SAT"
                 (true, sat (M.And (M.ge (lx "x"),
                                    M.And (M.ge (lx "y"),
                                           M.le (lin [("x", 1), ("y", 1)] (~10))))))
      val () = checkBool "0<x<1 SAT (rational)"
                 (true, sat (M.And (M.gt (lx "x"), M.lt (lin [("x", 1)] (~1)))))
      val () = checkBool "x=0 via eqZero, then x<0 UNSAT"
                 (true, unsat (M.And (M.eqZero (lx "x"), M.lt (lx "x"))))

      val () = section "Boolean structure & constants"
      val () = checkBool "TrueF is SAT" (true, sat M.TrueF)
      val () = checkBool "FalseF is UNSAT" (true, unsat M.FalseF)
      val () = checkBool "a=b & not(a=b) UNSAT" (true, unsat (M.And (eq a b, ne a b)))
      val () = checkBool "Iff(a=b, b=a) SAT" (true, sat (M.Iff (eq a b, eq b a)))
      val () = checkBool "Imp chain a=b -> (b=c -> a=c) is valid (negation UNSAT)"
                 (true, unsat (M.And (eq a b, M.And (eq b c, ne a c))))

      val () = section "lazy DPLL(T) refinement loop"
      (* the single Boolean model is theory-inconsistent: one refinement round
         then UNSAT, so `rounds` = 2. *)
      val () = checkInt "transitivity conflict needs 2 rounds"
                 (2, M.rounds (M.And (eq a b, M.And (eq b c, ne a c))))
      val () = checkInt "already theory-consistent needs 1 round"
                 (1, M.rounds (eq a b))

      val () = section "EUF + LRA combined (disjoint signatures)"
      val () = checkBool "EUF-sat & LRA-sat -> SAT"
                 (true, sat (M.And (eq a b, M.And (M.gt (lx "x"), M.lt (lin [("x", 1)] (~1))))))
      val () = checkBool "EUF-unsat & LRA-sat -> UNSAT"
                 (true, unsat (M.And (M.And (eq a b, ne a b), M.gt (lx "x"))))
    in
      Harness.run ()
    end

  val run = runAll
end
