-- Prove2me | solution 3 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm64_master_cycle9_summary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:57.582646+00:00
-- url     : https://prove2.me/submissions/ae0ac564-ad90-4244-a85f-e8b1a4c37e7e

import Mathlib
import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution :
    (6 * 25 < 8 * 19) ∧
    (10000 * (3 * (320000 - 276394)) > 7658 * (1000000 - 3 * 276394)) ∧
    ((25 : Int) - 3 * 8 = 1) ∧
    (0 < 17 * 25 - 8 * 25 - 8 * 17) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
