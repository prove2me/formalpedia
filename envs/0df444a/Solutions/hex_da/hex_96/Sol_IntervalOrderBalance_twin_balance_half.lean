-- Prove2me | solution 1 for IntervalOrderBalance.twin_balance_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:26:26.334482+00:00
-- url     : https://prove2.me/submissions/93a394a4-e95d-4da8-a97b-dbfb934899c4

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (e_xy e_yx : Nat) (hsym : e_xy = e_yx) :
    3 * e_xy ≥ e_xy + e_yx ∧ 2 * e_xy = e_xy + e_yx := by
  subst hsym
  have h2 : 2 * e_xy = e_xy + e_xy := Nat.two_mul e_xy
  refine ⟨?_, h2⟩
  rw [← h2]
  exact Nat.mul_le_mul_right e_xy (by decide : 2 ≤ 3)
