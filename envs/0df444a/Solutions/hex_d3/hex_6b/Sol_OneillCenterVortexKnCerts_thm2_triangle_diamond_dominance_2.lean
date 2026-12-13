-- Prove2me | solution 2 for OneillCenterVortexKnCerts.thm2_triangle_diamond_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:37.7653+00:00
-- url     : https://prove2.me/submissions/f91e49f2-b976-487d-967e-a9bed66ac56c

import Mathlib
theorem solution :
    Nat.blt 11 (3 * 9) = true ∧
    Nat.blt (3 * 9) (26 * 2) = true ∧
    Nat.blt (5 * 9) (26 * 2) = true ∧
    Nat.blt 26 32 = true ∧
    Nat.beq (25 * 9) (3 * 75) = true := by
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
