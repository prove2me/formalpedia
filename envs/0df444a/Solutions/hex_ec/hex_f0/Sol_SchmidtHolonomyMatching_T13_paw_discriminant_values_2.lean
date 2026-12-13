-- Prove2me | solution 2 for SchmidtHolonomyMatching.T13_paw_discriminant_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:07.334915+00:00
-- url     : https://prove2.me/submissions/8cd191bf-121a-4587-8caf-1462f9a99a8a

import Mathlib
theorem solution :
    (2 * 2 - 2 * 2 + 17 : Int) = 17 ∧
    (3 * 3 - 2 * 3 + 17 : Int) = 20 ∧
    (4 * 4 - 2 * 4 + 17 : Int) = 25 := by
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
