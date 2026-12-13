-- Prove2me | solution 2 for Width3Beyond3Tenths.thm41_degenerate_and_case3A_floors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:12.927619+00:00
-- url     : https://prove2.me/submissions/3fccc395-99ef-4c15-bacb-86cbe4cd9930

import Mathlib
import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths
theorem solution :
    (1 : Int) * 10000 > 3045 * 3 ∧ (2 : Int) * 10000 > 3045 * 5 ∧ (1 : Int) * 10000 > 3045 * 2 := by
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
