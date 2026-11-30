-- Prove2me | solution 1 for Auto.aux_gaussianWeightMoment_square_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:08.275184+00:00
-- url     : https://prove2.me/submissions/3a5b53e5-93ab-4d50-8289-e235ee07d67b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    (∑' a : ℕ, ((a : ℝ) + 1) ^ (2 : ℕ) * (17 / 24 : ℝ) ^ a) =
      23616 / 343 := by
  let r : ℝ := 17 / 24
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    norm_num [Real.norm_eq_abs]
  have h₁ := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr
  have h₂ := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr
  have hsum := (h₂.mul_left (2 : ℝ)).sub h₁
  have hterm (a : ℕ) :
      ((a : ℝ) + 1) ^ (2 : ℕ) * r ^ a =
        2 * ((↑((a + 2).choose 2) : ℝ) * r ^ a) -
          (↑((a + 1).choose 1) : ℝ) * r ^ a := by
    rw [Nat.cast_choose_two]
    simp
    ring
  calc
    (∑' a : ℕ, ((a : ℝ) + 1) ^ (2 : ℕ) * (17 / 24 : ℝ) ^ a) =
        2 * (1 / (1 - r) ^ (2 + 1)) - 1 / (1 - r) ^ (1 + 1) := by
      rw [← hsum.tsum_eq]
      apply tsum_congr
      intro a
      exact hterm a
    _ = 23616 / 343 := by
      dsimp [r]
      norm_num
end Auto
