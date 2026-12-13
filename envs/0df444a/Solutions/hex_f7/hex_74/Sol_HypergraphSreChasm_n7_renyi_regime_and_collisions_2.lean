-- Prove2me | solution 2 for HypergraphSreChasm.n7_renyi_regime_and_collisions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:27.143457+00:00
-- url     : https://prove2.me/submissions/dd704fc4-d216-4ce9-95b5-16c7f61e63d0

import Mathlib
import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm
theorem solution :
    (1 + 1 * 4 + 30 * 16 + 96 * 64 : Nat) = 6629 ∧
    (1 + 63 * 16 + 64 * 64 : Nat) = 5105 ∧
    (1 * 2 + 30 * 4 + 96 * 6 : Nat) = 698 ∧
    (63 * 4 + 64 * 6 : Nat) = 636 ∧
    592 * 1024 = 16384 * 37 ∧
    760 * 2048 = 16384 * 95 ∧
    (4928 : Nat) < 5168 ∧
    (4096 * 64 + 63 * 64 + 64 : Nat) < 4096 * 64 + 4096 + 30 * 64 + 96 ∧
    (382 : Nat) < 592 := by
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
