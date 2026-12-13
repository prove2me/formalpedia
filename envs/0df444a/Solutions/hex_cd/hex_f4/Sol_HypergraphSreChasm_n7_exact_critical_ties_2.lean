-- Prove2me | solution 2 for HypergraphSreChasm.n7_exact_critical_ties
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:23.621475+00:00
-- url     : https://prove2.me/submissions/01a04e56-7c78-43c0-b0ba-34fa88b8dfb9

import Mathlib
import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm
theorem solution :
    (1 * 1024 + 30 * 32 + 96 : Nat) = 65 * 32 ∧
    (63 * 32 + 64 : Nat) = 65 * 32 ∧
    (1024 + 65 : Nat) = 1089 ∧
    (33 * 33 : Nat) = 1089 ∧
    (128 * 1024 : Nat) = 2 ^ 17 ∧
    (1 * 512 + 126 * 8 : Nat) = 1520 ∧
    (13 * 64 + 82 * 8 + 32 : Nat) = 1520 ∧
    (512 + 1520 : Nat) = 127 * 16 ∧
    (128 * 32 : Nat) = 4096 := by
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
