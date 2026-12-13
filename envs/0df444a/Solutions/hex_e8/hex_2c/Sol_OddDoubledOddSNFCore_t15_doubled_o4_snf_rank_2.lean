-- Prove2me | solution 2 for OddDoubledOddSNFCore.t15_doubled_o4_snf_rank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:22.889462+00:00
-- url     : https://prove2.me/submissions/7c1ee9f9-493c-4098-b879-4558818c1d06

import Mathlib
import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore
theorem solution :
    2 + 5 + 1 + 62 = doubledVertexCount 4 ∧
    40 + 14 + 2 + 8 + 4 + 1 + 1 = doubledVertexCount 4 := by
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
