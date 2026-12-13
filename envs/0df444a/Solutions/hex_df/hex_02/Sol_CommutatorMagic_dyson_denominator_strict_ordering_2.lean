-- Prove2me | solution 2 for CommutatorMagic.dyson_denominator_strict_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:14.467833+00:00
-- url     : https://prove2.me/submissions/9b0b6ba9-55fc-40b4-802b-aefdd4e8aa16

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution (m k : Nat) :
    2 * (m - k) < 2 * (m - k) + 1 ∧
    2 * (m - k) + 1 < 2 * (m - k) + 2 ∧
    2 * (m - k) + 2 < 2 * (m - k) + 4 := by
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
