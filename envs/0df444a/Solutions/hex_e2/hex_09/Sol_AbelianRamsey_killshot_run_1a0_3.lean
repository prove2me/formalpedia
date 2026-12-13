-- Prove2me | solution 3 for AbelianRamsey.killshot_run_1a0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:17.153072+00:00
-- url     : https://prove2.me/submissions/d966d956-27da-409b-ba26-fb2d898b23fe

import Mathlib
import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey
theorem solution (a : Nat) (ha : 3 ≤ a) :
    let m := (a + 4) / 3
    1 ≤ m ∧ 2 * m - 1 ≤ a ∧ 2 * m ≤ a + 1 ∧ a + 1 ≤ 3 * m - 1 ∧ 3 * m - 1 ≤ a + 3 := by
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
