-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.coxeter_biconvex_triple_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:55:45.667776+00:00
-- url     : https://prove2.me/submissions/cc1f6185-b27e-428f-b3fe-9f8c2d744c63

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (xi xk xj : Nat)
    (hi : xi = 0 ∨ xi = 1) (hk : xk = 0 ∨ xk = 1) (hj : xj = 0 ∨ xj = 1)
    (h_no010 : ¬(xi = 0 ∧ xk = 1 ∧ xj = 0))
    (h_no101 : ¬(xi = 1 ∧ xk = 0 ∧ xj = 1)) :
    xi * xk + xk * xj = xk + xi * xj := by
  rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
