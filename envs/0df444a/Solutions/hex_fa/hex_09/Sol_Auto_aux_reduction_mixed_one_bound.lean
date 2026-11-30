-- Prove2me | solution 1 for Auto.aux_reduction_mixed_one_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:42:37.019137+00:00
-- url     : https://prove2.me/submissions/ffebeea5-7d80-420a-9c30-eb9092587ccd

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a9.hex_2e.Thm_Auto_aux_reduction_fixed_scaling_w0
public import Theorems.hex_64.hex_28.Thm_Auto_aux_reduction_mixed_dichotomy_swap
public import Theorems.hex_3a.hex_25.Thm_Auto_aux_reduction_three_rpow_seven_six_le_four
public import Theorems.hex_64.hex_82.Thm_Auto_aux_orthogonalDecay_from_domination
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
      8 *
        (scaledBracketBumpReal (7 / 6 : ℝ) t (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) := by
  let X : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) t (w0 - w1) *
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1)
  let Y : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) t w1 *
    scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0)
  let Z : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1) *
    scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0)
  have hraw := aux_orthogonalDecay_from_domination
    (A := (3 : ℝ)) (n₀ := (7 / 6 : ℝ)) (n₁ := (7 / 6 : ℝ))
    (s₀ := t) (s₁ := lam) (u₀ := w1) (u₁ := w0 + w1)
    (p₀ := Real.sqrt 2 * w0) (p₁ := w0 - w1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hlam
    (aux_reduction_mixed_dichotomy_swap w0 w1)
  have hcoef : max (Real.rpow 3 (7 / 6 : ℝ)) (Real.rpow 3 (7 / 6 : ℝ)) ≤ 4 := by
    simpa using aux_reduction_three_rpow_seven_six_le_four
  have hX : 0 ≤ X := by
    dsimp [X]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
  have hYle : Y ≤ 2 * Z := by
    dsimp [Y, Z]
    calc
      scaledBracketBumpReal (7 / 6 : ℝ) t w1 *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) ≤
        (2 * scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1)) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) :=
        mul_le_mul_of_nonneg_right
          (aux_reduction_fixed_scaling_w0 t w1 ht)
          (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      _ = 2 * (scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * w1) *
          scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0)) := by ring
  have hinside : X + Y ≤ 2 * (X + Z) := by nlinarith
  have hXY : 0 ≤ X + Y := add_nonneg hX hY
  suffices h : scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) *
      scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤ 8 * (X + Z) by
    simpa [X, Z, mul_comm] using h
  calc
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) t w1 ≤
        max (Real.rpow 3 (7 / 6 : ℝ)) (Real.rpow 3 (7 / 6 : ℝ)) * (X + Y) := by
          simpa [X, Y, mul_comm, add_comm] using hraw
    _ ≤ 4 * (X + Y) := mul_le_mul_of_nonneg_right hcoef hXY
    _ ≤ 4 * (2 * (X + Z)) := mul_le_mul_of_nonneg_left hinside (by norm_num)
    _ = 8 * (X + Z) := by ring
end Auto
