-- Prove2me | solution 1 for SchmidtHolonomyMatching.T29_dc5_cubic_positive_all_d_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:34:55.88786+00:00
-- url     : https://prove2.me/submissions/89d4ab29-9a97-4dc4-9ea6-1a2c28185e40

import Mathlib
theorem solution (d : Int) (hd : 5 ≤ d) :
    0 < d * d * d - 7 * (d * d) + 11 * d - 4 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd), mul_nonneg (mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd)) (sub_nonneg.2 hd)]
