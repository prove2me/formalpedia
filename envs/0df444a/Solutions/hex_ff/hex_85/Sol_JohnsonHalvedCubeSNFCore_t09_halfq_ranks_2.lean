-- Prove2me | solution 2 for JohnsonHalvedCubeSNFCore.t09_halfq_ranks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:01.369495+00:00
-- url     : https://prove2.me/submissions/0393bbb8-50b8-4ad4-a922-aa6976d11610

import Mathlib
import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore
theorem solution :
    4 + 1 + 3 = halfCubeOrder 4 ∧
    5 + 1 + 10 = halfCubeOrder 5 ∧
    6 + 1 + 25 = halfCubeOrder 6 ∧
    7 + 1 + 56 = halfCubeOrder 7 ∧
    8 + 1 + 119 = halfCubeOrder 8 := by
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
