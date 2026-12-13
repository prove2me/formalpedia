-- Prove2me | solution 2 for HypergraphSreChasm.n4_quartic_strictly_below_ccz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:43.954182+00:00
-- url     : https://prove2.me/submissions/aa4c9054-abb2-49d5-81af-b2fce566b2ec

import Mathlib
import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm
theorem solution :
    (1 + 15 + 16 : Nat) = 32 ∧
    32 * 2 ^ 11 = 65536 ∧
    (11 * 512 : Nat) < 197 * 32 ∧
    (197 : Nat) < 512 ∧
    (19 * 32 : Nat) < 11 * 64 := by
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
