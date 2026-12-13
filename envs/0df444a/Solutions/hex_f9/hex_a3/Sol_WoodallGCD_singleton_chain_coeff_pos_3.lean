-- Prove2me | solution 3 for WoodallGCD.singleton_chain_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:14.240339+00:00
-- url     : https://prove2.me/submissions/c878a038-4572-44b0-b095-07831b5e51f9

import Mathlib
import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD
theorem solution (τ i0 j : Nat) (hi0 : i0 < τ) (_hj : j < τ) (hne : j ≠ i0) :
    (if i0 > j then (τ : Int) else 0) + (j : Int) - (i0 : Int) ≥ 1 := by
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
