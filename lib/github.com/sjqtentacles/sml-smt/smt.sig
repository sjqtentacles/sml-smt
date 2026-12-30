(* smt.sig

   A small SMT solver in pure Standard ML, built on the vendored `sml-sat` DPLL
   core via the classic lazy DPLL(T) (a.k.a. "offline" SMT) loop:

     1. abstract every distinct theory atom to a Boolean variable;
     2. Tseitin-encode the formula's Boolean structure to CNF;
     3. ask the SAT solver for a propositional model;
     4. check the assigned theory literals for theory consistency;
     5. if T-inconsistent, add the blocking clause (the negation of the failing
        literals) and go back to step 3; otherwise report SAT.

   Two quantifier-free theories are supported, over disjoint signatures so the
   combination is sound without Nelson-Oppen:

     - EUF: equality with uninterpreted functions, decided by congruence
       closure over a union-find;
     - LRA: linear real (rational) arithmetic, decided by Fourier-Motzkin
       elimination.  Atoms are `<= 0` and `< 0`; build `= 0`, `>= 0`, `> 0`
       with the smart constructors.

   No FFI, threads, clock or randomness: deterministic and byte-identical under
   MLton and Poly/ML.  Internally linear feasibility uses arbitrary-precision
   integers so Fourier-Motzkin never overflows. *)

signature SMT =
sig
  (* uninterpreted terms for EUF *)
  datatype term = Const of string | Fn of string * term list

  (* a linear form  c1*x1 + ... + cn*xn + k  (the trailing int is the constant k) *)
  type linear = (string * int) list * int

  datatype atom =
      Eq of term * term      (* EUF: t1 = t2 *)
    | Le of linear           (* LRA: form <= 0 *)
    | Lt of linear           (* LRA: form <  0 *)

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

  (* linear-arithmetic smart constructors (build formulas).  Any int is fine as a
     coefficient or constant: a form that cannot be normalised or negated in int
     is kept as given, and `ge`/`gt` then build a negated `Lt`/`Le`. *)
  val le : linear -> formula       (* form <= 0 *)
  val lt : linear -> formula       (* form <  0 *)
  val ge : linear -> formula       (* form >= 0 *)
  val gt : linear -> formula       (* form >  0 *)
  val eqZero : linear -> formula   (* form  = 0 *)

  (* helpers for assembling linear forms (`negLin` computes in int, so it can
     overflow on the smallest one) *)
  val negLin : linear -> linear
  val constLin : int -> linear     (* the constant form k *)
  val varLin : string -> linear    (* the form 1*x *)

  (* main entry points *)
  val solve  : formula -> result
  val isSat  : formula -> bool

  (* number of DPLL(T) refinement rounds the last `solve`/`isSat` used (1 means
     the first propositional model was already theory-consistent).  Useful for
     observing the lazy loop in tests/demos. *)
  val rounds : formula -> int

  (* theory decision procedures, exposed for direct use and testing *)

  (* congruence closure: given asserted equalities and disequalities, is the
     conjunction satisfiable?  (false iff some disequality is forced equal). *)
  val eufConsistent : (term * term) list -> (term * term) list -> bool

  (* Fourier-Motzkin: is the conjunction of linear constraints feasible over
     the rationals?  Each constraint is (form, strict): strict=true means
     `form < 0`, strict=false means `form <= 0`. *)
  val lraFeasible : (linear * bool) list -> bool
end
