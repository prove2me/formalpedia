-- Prove2me | solution 2 for YM198.thm3_su13_higher_tensor_casimirs_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.594523+00:00
-- url     : https://prove2.me/submissions/12f8ee17-628c-4135-86dd-b0ff74a53836

import Mathlib
theorem solution :
    (4 * 13 * 13 - 16 = 660) ∧
    (4 * 13 * 13 + 4 * 13 - 16 = 712) ∧
    (4 * 13 * 13 + 4 * 13 = 728) ∧
    (5 * 13 * 13 - 8 * 13 - 1 = 740) ∧
    (6 * 13 * 13 - 20 * 13 - 16 = 738) ∧
    (6 * 13 * 13 - 18 * 13 - 36 = 744) ∧
    (6 * 13 * 13 - 16 * 13 - 4 = 802) ∧
    (6 * 13 * 13 - 12 * 13 = 858) ∧
    (7 * 13 * 13 - 30 * 13 - 25 = 768) ∧
    (7 * 13 * 13 - 28 * 13 - 49 = 770) := by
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
