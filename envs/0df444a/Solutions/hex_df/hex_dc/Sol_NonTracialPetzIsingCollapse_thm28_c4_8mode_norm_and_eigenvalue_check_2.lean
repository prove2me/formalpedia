-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm28_c4_8mode_norm_and_eigenvalue_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:12.832966+00:00
-- url     : https://prove2.me/submissions/f56d7260-c157-4dfe-ba89-175ea719e5ce

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse
theorem solution :
    (2 * 4 + 4 * 3 + 2 * 2 : Int) = 24 ∧
    4 * 1 * 3 = 2 * 3 * 2 ∧
    2 * 1 * 6 = 2 * 3 * 2 := by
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
