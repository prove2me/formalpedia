-- Prove2me | solution 1 for FiniteFreeRootGaps.dyson_rate_lower_bound_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:15:50.184953+00:00
-- url     : https://prove2.me/submissions/8afe9b80-95a2-419a-b79d-b160ef28265e

import Mathlib
theorem solution (L R m : Nat) (hodd : L + R + 2 = 2 * m + 1) :
    4 * ((L + 1) * (R + 1)) + 1 ≤ (2 * m + 1) * (2 * m + 1) := by
  rw [← hodd]
  have h : (L:Int) - R ≠ 0 := by omega
  have h1 : 1 ≤ ((L:Int) - R)^2 := by
    have := sq_pos_of_ne_zero h
    omega
  zify
  nlinarith [h1]
