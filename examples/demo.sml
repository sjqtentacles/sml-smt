(* demo.sml - a few classic SMT queries decided by the lazy DPLL(T) loop over
   the vendored SAT solver.  Deterministic: identical output on every run and
   both compilers. *)

structure M = Smt

val a = M.Const "a" and b = M.Const "b" and c = M.Const "c"
fun f x = M.Fn ("f", [x])
fun eq x y = M.Atom (M.Eq (x, y))
fun ne x y = M.Not (eq x y)
fun lx s = M.varLin s
fun show r = case r of M.SAT => "SAT" | M.UNSAT => "UNSAT"

val () = print "EUF (equality + uninterpreted functions):\n"
val euf = M.And (eq a b, M.And (eq b c, ne (f a) (f c)))
val () = print "  a = b  &  b = c  &  f(a) <> f(c)\n"
val () = print ("    => " ^ show (M.solve euf)
                ^ "  (after " ^ Int.toString (M.rounds euf) ^ " DPLL(T) rounds)\n")
val euf2 = M.And (eq a b, eq (f a) (f c))
val () = print "  a = b  &  f(a) = f(c)\n"
val () = print ("    => " ^ show (M.solve euf2) ^ "\n")

val () = print "\nLRA (linear rational arithmetic):\n"
val lra = M.And (M.ge (([("x", 1)], ~2)),
                 M.And (M.le ([("x", 1), ("y", 1)], ~2), M.ge (([("y", 1)], ~1))))
val () = print "  x >= 2  &  x + y <= 2  &  y >= 1\n"
val () = print ("    => " ^ show (M.solve lra) ^ "\n")
val lra2 = M.And (M.gt (lx "x"), M.lt (([("x", 1)], ~1)))
val () = print "  0 < x  &  x < 1   (satisfiable over the rationals)\n"
val () = print ("    => " ^ show (M.solve lra2) ^ "\n")

val () = print "\nDisjunction handled by the SAT engine:\n"
val branch = M.And (M.Or (eq a b, eq b c), M.And (ne a b, ne b c))
val () = print "  (a = b | b = c)  &  a <> b  &  b <> c\n"
val () = print ("    => " ^ show (M.solve branch) ^ "\n")
