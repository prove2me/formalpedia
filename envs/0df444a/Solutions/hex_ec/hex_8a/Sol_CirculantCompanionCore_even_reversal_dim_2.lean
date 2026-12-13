-- Prove2me | solution 2 for CirculantCompanionCore.even_reversal_dim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:39:48.840138+00:00
-- url     : https://prove2.me/submissions/0cf824cf-c683-465e-bd0b-c0e55f7fe8f2

import Mathlib
import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore
theorem solution (m : Nat) (hm : 1 ≤ m) :
    1 + 1 + (m - 1) + (m - 1) = 2 * m := by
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
