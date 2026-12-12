-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.quad_concave_pos_0H
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:18.960067+00:00
-- url     : https://prove2.me/submissions/87c92169-fa62-4612-9bdc-f3000a562156

import Mathlib

theorem solution (a0 a1 a2 H t : Int)
    (hH : 0 < H) (ha2 : 0 ≤ a2) (ht0 : 0 ≤ t) (htH : t ≤ H)
    (hf0 : 0 < a0) (hfH : 0 < a0 + a1 * H - a2 * (H * H)) :
    0 < a0 + a1 * t - a2 * (t * t) := by
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 htH), mul_nonneg ha2 (mul_nonneg ht0 (sub_nonneg.2 htH)), mul_nonneg (sub_nonneg.2 htH) ht0, mul_nonneg ha2 ht0, mul_nonneg ha2 (sub_nonneg.2 htH), mul_pos hH hf0]
