-- Prove2me | solution 2 for SymmetricDesignLeviSNFCore.t12_pg2_corner_checks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:27.7086+00:00
-- url     : https://prove2.me/submissions/e0da301e-44ae-49bb-852d-de0766db8be3

import Mathlib
import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore
theorem solution :
    5 * 7 - 2 * 3 - 2 = 27 ∧ 7 - 2 * 3 + 2 = 3 ∧
    5 * 13 - 2 * 4 - 2 = 55 ∧ 13 - 2 * 4 + 2 = 7 ∧
    5 * 21 - 2 * 5 - 2 = 93 ∧ 21 - 2 * 5 + 2 = 13 ∧
    5 * 31 - 2 * 6 - 2 = 141 ∧ 31 - 2 * 6 + 2 = 21 := by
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
