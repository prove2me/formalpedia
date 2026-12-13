-- Prove2me | solution 2 for BipyramidDoubleHubConesSNFCore.t04_bipyr_even_tau_products
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:00.897315+00:00
-- url     : https://prove2.me/submissions/4fe346a2-f1e9-486d-8958-9d9fbac7e126

import Mathlib
import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore
theorem solution :
    2 * 8 * 24 = 6 * 4 * chebU2 2 ^ 2 ∧
    3 * 15 * 180 = 6 * 6 * chebU2 3 ^ 2 ∧
    4 * 112 * 336 = 6 * 8 * chebU2 4 ^ 2 ∧
    9 * 40545 * 486540 = 6 * 18 * chebU2 9 ^ 2 := by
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
