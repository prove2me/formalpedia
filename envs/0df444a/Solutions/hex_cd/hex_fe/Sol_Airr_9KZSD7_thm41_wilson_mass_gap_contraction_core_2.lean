-- Prove2me | solution 2 for Airr_9KZSD7.thm41_wilson_mass_gap_contraction_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.725614+00:00
-- url     : https://prove2.me/submissions/1a6d3012-e6eb-433b-a55e-b0df04931417

import Mathlib
import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7
theorem solution :
    Nat.beq (8 * 46492045004 + 112 * 7498726079) 1211793680880 = true ∧
    Nat.blt (1211793680880 * 1211793680880) (1469163271888 * 1000000000000) = true ∧
    Nat.blt 999755154843 1000000000000 = true := by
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
