-- Prove2me | solution 2 for QuantumMarginalMonogamy.shadow_dual_n9_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:29.697416+00:00
-- url     : https://prove2.me/submissions/a39a7abd-3836-4b26-afca-dceb2929d350

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (A1 A2 A3 A4 : Int)
    (hS8 : 0 ≤ 18 - 14 * A1 + 10 * A2 - 6 * A3 + 2 * A4)
    (hW2 : 0 ≤ 36 - 16 * A1 + 4 * A2)
    (hW3 : 0 ≤ -84 + 56 * A1 - 28 * A2 + 8 * A3)
    (hT3 : 0 ≤ 8 * A3 - 84) :
    9 ≤ A4 := by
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
