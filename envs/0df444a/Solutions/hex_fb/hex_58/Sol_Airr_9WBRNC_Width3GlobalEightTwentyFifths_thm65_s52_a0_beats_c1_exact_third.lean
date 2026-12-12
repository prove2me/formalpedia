-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm65_s52_a0_beats_c1_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:50:43.783251+00:00
-- url     : https://prove2.me/submissions/f210cdb0-5dcd-43aa-be1e-6eccfacaac12

import Mathlib

theorem solution (D zn yn : Int)
    (hD : 0 < D) (hzn0 : 0 ≤ zn) (hzn_hi : 2 * zn ≤ D)
    (hyn0 : 0 ≤ yn) (hyn_hi : 3 * (D + 2 * zn) * yn ≤ D * (D + zn)) :
    D * D * (D + zn) < 3 * (D - zn - yn) * (D * (D + 2 * zn) + yn * (D + 3 * zn)) := by
  nlinarith [mul_nonneg hzn0 hyn0, mul_nonneg hyn0 hyn0, mul_nonneg hzn0 hzn0, mul_pos hD hD, mul_nonneg hD.le hyn0, mul_nonneg hD.le hzn0, mul_nonneg (mul_nonneg hzn0 hyn0) hD.le, mul_nonneg (sub_nonneg.2 hyn_hi) hD.le, mul_nonneg (sub_nonneg.2 hyn_hi) hzn0, mul_nonneg (sub_nonneg.2 hyn_hi) hyn0]
