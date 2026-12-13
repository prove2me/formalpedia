-- Prove2me | solution 2 for QuantumMolecularMotors.T27_exact_peak_window_bracketed_324_325
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:35.695418+00:00
-- url     : https://prove2.me/submissions/2abf3de7-0270-4dc9-af9c-19b7a51105c0

import Mathlib
theorem solution :
    360 * 360 * 5 < 805 * 805 ∧ 9000 * 9000 * 5 > 20124 * 20124 := by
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
