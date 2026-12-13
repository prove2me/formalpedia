-- Prove2me | solution 2 for HelmGearSNFCore.t08_gear_odd_chebR_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:39:50.158471+00:00
-- url     : https://prove2.me/submissions/92c944bd-60e3-4518-b6f6-9791d708f7b2

import Mathlib
import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore
theorem solution :
    chebR 1 = 5 ∧ chebR 2 = 19 ∧ chebR 3 = 71 ∧ chebR 4 = 265 := by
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
