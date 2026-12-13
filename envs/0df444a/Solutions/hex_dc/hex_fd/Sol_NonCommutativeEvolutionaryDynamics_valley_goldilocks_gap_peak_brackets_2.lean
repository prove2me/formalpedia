-- Prove2me | solution 2 for NonCommutativeEvolutionaryDynamics.valley_goldilocks_gap_peak_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:26.615107+00:00
-- url     : https://prove2.me/submissions/7f2f0f8a-2263-4082-957f-0192195b5d86

import Mathlib
import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics
theorem solution :
    Qv_goldilocks 354 100 < 0 ∧
    0 < Qv_goldilocks 355 100 ∧
    0 < Qv_goldilocks 127 100 ∧
    Qv_goldilocks 128 100 < 0 ∧
    Qv_goldilocks 67 100 < 0 ∧
    0 < Qv_goldilocks 68 100 ∧
    0 < Qv_goldilocks 41 100 ∧
    Qv_goldilocks 42 100 < 0 ∧
    354 - 128 = 226 ∧
    226 > 200 ∧
    600 - (354 + 127 + 67 + 41) = 11 ∧
    169 - 100 < 2 * 35 := by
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
