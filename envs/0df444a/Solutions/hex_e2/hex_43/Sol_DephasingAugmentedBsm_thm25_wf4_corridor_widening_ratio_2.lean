-- Prove2me | solution 2 for DephasingAugmentedBsm.thm25_wf4_corridor_widening_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:01.192804+00:00
-- url     : https://prove2.me/submissions/ac667646-ac56-4901-b49a-f3aaa3fd4582

import Mathlib
import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2
theorem solution :
    -- (88 / 117) / (143 / 5112) = (88 * 5112) / (117 * 143) = 449856 / 16731 > 268 / 10
    268 * (117 * 143) < 10 * (88 * 5112) ∧
    10 * (88 * 5112) < 269 * (117 * 143) := by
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
