-- Prove2me | solution 3 for SchmidtHolonomyMatching.T21_c5_d2_numerical_corridor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:44.45926+00:00
-- url     : https://prove2.me/submissions/f956cb68-e8ba-4896-9fb6-da7e21facdef

import Mathlib
theorem solution :
    ((141 : Int) * 141 < 2 * 100 * 100) ∧ ((5 : Int) * 100 * 100 < 224 * 224) := by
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
