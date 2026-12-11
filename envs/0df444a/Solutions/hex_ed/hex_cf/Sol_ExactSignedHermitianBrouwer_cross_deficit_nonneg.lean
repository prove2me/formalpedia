-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.cross_deficit_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:04:15.853638+00:00
-- url     : https://prove2.me/submissions/df1f1f5a-9378-48c1-97ae-c8bdcc0a8cab

import Mathlib
theorem solution (D q p : Int)
    (hq0 : 0 <= q) (hq : 2 * q <= D) (hp0 : 0 <= p) (hp : 2 * p <= D) :
    2 * q * p <= D * min q p := by
  rcases le_total q p with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith
