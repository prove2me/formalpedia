-- Prove2me | solution 2 for QuantumIonChannels.T32_bendixson_dulac_quenched_witness_A2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:05.471012+00:00
-- url     : https://prove2.me/submissions/b2878bc9-50f2-4c1f-8076-3b5974d7b461

import Mathlib
theorem solution :
    27 * 1 * (2 * 2 + 2 * 1 + 5 * 5) * (20 * 20)
    < 256 * 2 * ((2 + 1) * (2 + 1) * (2 + 1)) * (9 * 9) := by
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
