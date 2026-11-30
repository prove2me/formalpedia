-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_B2_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:51.781971+00:00
-- url     : https://prove2.me/submissions/8cc077dc-901b-4961-98ac-a288d0f73b19

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (x₀ x₁ s₀ s₁ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ => scaledBracketBump 2 s₀ (x₀ - p) *
      scaledBracketBump 2 s₁ (x₁ - p)) := by
  have hleft : Integrable (fun p : ℝ => scaledBracketBump 2 s₀ (x₀ - p)) := by
    convert aux_integrable_scaledBracketBumpReal_translate 2 s₀ x₀
      (by norm_num) hs₀ using 1
    funext p
    rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
  have hright : Integrable (fun p : ℝ => scaledBracketBump 2 s₁ (x₁ - p)) := by
    convert aux_integrable_scaledBracketBumpReal_translate 2 s₁ x₁
      (by norm_num) hs₁ using 1
    funext p
    rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
  refine hleft.mul_bdd (c := s₁⁻¹) hright.aestronglyMeasurable ?_
  filter_upwards [] with p
  rw [Real.norm_eq_abs,
    abs_of_nonneg (aux_scaledBracketBump_nonneg 2 hs₁ _)]
  exact aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv hs₁
end Auto.aux_caseTwo.ScratchCase2Fourier
