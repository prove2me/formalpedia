-- Prove2me | solution 2 for QuantumKineticProofreading.T19_central_binomial_strict_growth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:17.217776+00:00
-- url     : https://prove2.me/submissions/c08a6c49-95be-445b-9fce-a0dcea7b6733

import Mathlib
import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading
theorem solution :
    centralBinom 0 < centralBinom 1 ∧
    centralBinom 1 < centralBinom 2 ∧
    centralBinom 2 < centralBinom 3 ∧
    centralBinom 3 < centralBinom 4 ∧
    centralBinom 4 < centralBinom 5 := by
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
