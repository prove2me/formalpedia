-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.cert_Z2xZ2xZ4_h010_6_6_4_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.606078+00:00
-- url     : https://prove2.me/submissions/fa23f7df-2f6e-4a56-b709-3cd20800156d

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution :
    z224_b1.length = 6 ∧ z224_b2.length = 6 ∧ z224_b3.length = 4 ∧
    z224_sum z224_b1 = (0, 0, 0) ∧ z224_sum z224_b2 = (0, 0, 0) ∧ z224_sum z224_b3 = (0, 0, 0) ∧
    z224_h_compat z224_b1 = true ∧ z224_h_compat z224_b2 = true ∧ z224_h_compat z224_b3 = true ∧
    z224_all_elems.all (fun x => (z224_b1 ++ z224_b2 ++ z224_b3).contains x) = true ∧
    (z224_b1 ++ z224_b2 ++ z224_b3).length = 16 := by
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
