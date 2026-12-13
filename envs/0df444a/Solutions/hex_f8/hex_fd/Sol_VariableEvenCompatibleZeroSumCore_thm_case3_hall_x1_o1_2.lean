-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_o1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:51.336142+00:00
-- url     : https://prove2.me/submissions/fb76d3a0-731b-4e4c-9f3d-f2d54fa42142

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution (K p d1 : Nat)
    (hK : 4 ≤ K) (h3p_le : 3 * p ≤ 2 * K)
    (hd1_K : d1 ≤ K - 3) (hd1_M : d1 ≤ 2 * K - 3 * p) :
    d1 ≤ (2 * K - 3 * p) - (K + 3 - 3 * p) := by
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
