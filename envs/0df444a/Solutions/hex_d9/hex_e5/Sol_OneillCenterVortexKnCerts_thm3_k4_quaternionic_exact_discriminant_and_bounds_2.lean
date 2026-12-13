-- Prove2me | solution 2 for OneillCenterVortexKnCerts.thm3_k4_quaternionic_exact_discriminant_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.040288+00:00
-- url     : https://prove2.me/submissions/07886145-e5e4-4738-8928-6e3e15311155

import Mathlib
theorem solution :
    Nat.beq (447 * 447 - 11577) (8 * 23529) = true ∧
    Nat.blt 11577 (143 * 143) = true ∧
    Nat.blt (107 * 107) 11577 = true ∧
    Nat.blt 11577 (108 * 108) = true ∧
    Nat.blt (447 - 108) (128 * 3) = true ∧
    Nat.blt (128 * 2) (447 - 108) = true := by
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
