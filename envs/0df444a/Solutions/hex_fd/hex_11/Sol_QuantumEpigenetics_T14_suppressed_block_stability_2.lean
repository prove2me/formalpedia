-- Prove2me | solution 2 for QuantumEpigenetics.T14_suppressed_block_stability
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:06.993807+00:00
-- url     : https://prove2.me/submissions/fe1a45a8-69b0-408d-ba4d-800eb570ca9d

import Mathlib
theorem solution (p q tr2 rdel : Int)
    (htan : p + q - tr2 = rdel) (hgt : q < p) :
    (2 * q - tr2) - rdel < 0 ∧ (2 * q - tr2) - rdel = -(p - q) := by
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
