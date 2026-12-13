-- Prove2me | solution 3 for QuantumSynapticPlasticity.T31_singular_limit_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:58.784573+00:00
-- url     : https://prove2.me/submissions/1271493d-51ca-4ce1-9b30-c4c21ae324b8

import Mathlib
theorem solution :
    (9 + 4 = 13) ∧ (2 * 9 = 18) ∧
    (4 + 1 = 5) ∧ (2 * 4 = 8) ∧
    (9 + 1 = 10) ∧ (2 * 9 = 18) := by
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
