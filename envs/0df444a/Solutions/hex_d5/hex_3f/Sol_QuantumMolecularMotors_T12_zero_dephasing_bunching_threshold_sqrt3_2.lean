-- Prove2me | solution 2 for QuantumMolecularMotors.T12_zero_dephasing_bunching_threshold_sqrt3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:35.674967+00:00
-- url     : https://prove2.me/submissions/ca6e2855-4708-48a8-b6ea-2804f375e80b

import Mathlib
theorem solution (d : Int) :
    (1 * 1) * (1 + 2) + (1 - 2) * (d * d) = 3 - d * d := by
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
