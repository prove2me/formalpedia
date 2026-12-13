-- Prove2me | solution 2 for ZeemanBochnerTwoLoopCerts.thm4_finite_complex_projector_diagonals
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:37.321362+00:00
-- url     : https://prove2.me/submissions/fe505d9d-af3f-4bf9-85e5-8a8a4ee142ce

import Mathlib
theorem solution :
    Nat.beq (6 - 3) 3 = true ∧
    Nat.beq (12 - 7) 5 = true ∧
    Nat.blt (3 * 6) (5 * 4) = true ∧
    Nat.beq (32 * 4) 128 = true ∧
    Nat.beq (2048 * 4) 8192 = true := by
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
