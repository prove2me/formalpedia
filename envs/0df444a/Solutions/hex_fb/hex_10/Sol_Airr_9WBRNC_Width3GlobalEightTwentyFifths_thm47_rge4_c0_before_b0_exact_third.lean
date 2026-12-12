-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm47_rge4_c0_before_b0_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:34.831269+00:00
-- url     : https://prove2.me/submissions/37d558b3-2a3a-4a40-9b86-cc9fa7a1b948

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution (n D : Int)
    (hD : 0 < D) (hn0 : 0 ≤ n) (hn3 : 3 * n ≤ D) :
    (D + n) * (17 * D - 15 * n) - 16 * D * (D - n) = D * D + 18 * D * n - 15 * n * n ∧
    0 < D * D + 18 * D * n - 15 * n * n := by
  have h1 : 0 < D * D := Int.mul_pos hD hD
  have h2 : n * (3 * n) ≤ n * D := Int.mul_le_mul_of_nonneg_left hn3 hn0
  have h3 : 0 ≤ D * n := Int.mul_nonneg (by omega) hn0
  exact ⟨by grind, by grind⟩
