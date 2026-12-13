-- Prove2me | solution 2 for LatinSquareMOLSSNFCore.t09_n8_l3_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:00.574491+00:00
-- url     : https://prove2.me/submissions/93a24949-e9dd-4b64-a788-ec9d4ed128c9

import Mathlib
import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore
theorem solution :
    distUnitExp 8 = 42 ∧ distMidExp 8 = 21 ∧ distTopFactor 8 = 105 ∧
    (18 + 1 + 2 + 22 + 2 + 2 + 16 + 1 : Nat) = 64 ∧
    (16 + 4 + 1 + 21 + 3 + 4 + 14 + 1 : Nat) = 64 := by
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
