-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.quad_concave_pos_0H
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:25:01.082486+00:00
-- url     : https://prove2.me/submissions/30547022-ddc3-4b5f-82a6-08e7f173a1b2

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (a0 a1 a2 H t : Int)
    (hH : 0 < H) (ha2 : 0 ≤ a2) (ht0 : 0 ≤ t) (htH : t ≤ H)
    (hf0 : 0 < a0) (hfH : 0 < a0 + a1 * H - a2 * (H * H)) :
    0 < a0 + a1 * t - a2 * (t * t) := by
  have hident :
      (a0 + a1 * t - a2 * (t * t)) * H
      = (H - t) * a0 + t * (a0 + a1 * H - a2 * (H * H)) + a2 * (t * (H - t)) * H := by
    have hL : (a0 + a1 * t - a2 * (t * t)) * H = a0 * H + a1 * (t * H) - a2 * (t * (t * H)) := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_assoc a1 t H, Int.mul_assoc a2 (t * t) H, Int.mul_assoc t t H]
    have hR1 : (H - t) * a0 = a0 * H - a0 * t := by
      rw [Int.sub_mul, Int.mul_comm H a0, Int.mul_comm t a0]
    have hR2 : t * (a0 + a1 * H - a2 * (H * H)) = a0 * t + a1 * (t * H) - a2 * (H * (t * H)) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_comm t a0, Int.mul_left_comm t a1 H,
          Int.mul_left_comm t a2 (H * H), Int.mul_left_comm t H H]
    have hR3 : a2 * (t * (H - t)) * H = a2 * (H * (t * H)) - a2 * (t * (t * H)) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
      have c1 : a2 * (t * H) * H = a2 * (H * (t * H)) := by
        rw [Int.mul_assoc, Int.mul_comm (t * H) H]
      have c2 : a2 * (t * t) * H = a2 * (t * (t * H)) := by
        rw [Int.mul_assoc, Int.mul_assoc t t H]
      rw [c1, c2]
    rw [hL, hR1, hR2, hR3]
    omega
  have h1 : 0 ≤ (H - t) * a0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ t * (a0 + a1 * H - a2 * (H * H)) := Int.mul_nonneg ht0 (by omega)
  have h3 : 0 ≤ a2 * (t * (H - t)) * H :=
    Int.mul_nonneg (Int.mul_nonneg ha2 (Int.mul_nonneg ht0 (by omega))) (by omega)
  have hpos_prod : 0 < (a0 + a1 * t - a2 * (t * t)) * H := by
    rw [hident]
    by_cases ht : t = 0
    · have hs : 0 < (H - t) * a0 := Int.mul_pos (by omega) hf0
      omega
    · have hs : 0 < t * (a0 + a1 * H - a2 * (H * H)) := Int.mul_pos (by omega) hfH
      omega
  by_cases hle : a0 + a1 * t - a2 * (t * t) ≤ 0
  · have : (a0 + a1 * t - a2 * (t * t)) * H ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega
  · omega
