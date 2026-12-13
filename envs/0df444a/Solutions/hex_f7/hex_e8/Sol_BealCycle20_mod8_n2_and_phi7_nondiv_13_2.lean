-- Prove2me | solution 2 for BealCycle20.mod8_n2_and_phi7_nondiv_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.980994+00:00
-- url     : https://prove2.me/submissions/fbde5cd0-58e5-439c-99ae-fd8c9ab33749

import Mathlib
import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20
theorem solution :
    (allUpTo 8 fun x => allUpTo 8 fun y => allUpTo 8 fun z =>
      if x % 2 == 0 && y % 2 == 0 then true
      else ((x ^ 14 + y ^ 14) % 8 != (5 * z * z) % 8)) = true ∧
    (allUpTo 13 fun a => allUpTo 13 fun b =>
      if a == 0 && b == 0 then true
      else (phi7Mod13 a b != 0)) = true := by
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
