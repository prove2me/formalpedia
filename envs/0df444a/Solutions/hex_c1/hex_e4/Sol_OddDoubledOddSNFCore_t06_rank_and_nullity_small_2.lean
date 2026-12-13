-- Prove2me | solution 2 for OddDoubledOddSNFCore.t06_rank_and_nullity_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:52.878745+00:00
-- url     : https://prove2.me/submissions/463ad2fc-7c40-4b26-be9d-ad33dcae9d77

import Mathlib
import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore
theorem solution :
    (rankD2O 3 = 6 ∧ nullD2O 3 = 14) ∧
    (rankD2O 4 = 8 ∧ nullD2O 4 = 62) ∧
    (rankD2O 5 = 10 ∧ nullD2O 5 = 242) ∧
    (rankD2O 6 = 12 ∧ nullD2O 6 = 912) := by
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
