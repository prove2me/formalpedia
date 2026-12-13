-- Prove2me | solution 2 for VextCinCvKstringCerts.interpolation_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.242458+00:00
-- url     : https://prove2.me/submissions/609d1c00-812b-41a9-b710-15a18c4ee5a6

import Mathlib
theorem solution :
    (6 + 4 = 10) ∧
    (6 * 5 = 3 * 10) ∧
    (6 + 30 = 36) ∧
    (6 * 6 = 36) ∧
    (Nat.blt 4 5 = true) ∧
    (Nat.blt 36 125 = true) ∧
    (6 + 78 = 84) ∧
    (6 * 14 = 84) ∧
    (Nat.blt 7 (5 * 14) = true) := by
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
