-- Prove2me | solution 2 for YM212.basepoint_delta6_exact_spectra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.014063+00:00
-- url     : https://prove2.me/submissions/fa6b113c-7ad1-4b43-a3de-cb5f1bcfe898

import Mathlib
theorem solution :
    (6 + 6 + 6 = 18) ∧
    (3 + 6 + 9 = 18) ∧
    (0 + 9 + 9 = 18) ∧
    (3 + 3 + 3 = 9) ∧
    (0 + 5 + 5 = 10) ∧
    (6 + 8 + 8 = 22) ∧
    (9 * 18 = 162) ∧
    (10 < 22) := by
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
