-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_occurrence_to_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:23.662349+00:00
-- url     : https://prove2.me/submissions/9e46e451-62f7-4573-9dd2-4b749aeee424

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_cf.hex_f8.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoLambda_spaced
public import Theorems.hex_bf.hex_34.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_negative_loss
public import Theorems.hex_89.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoSlotTerm_nonneg
public import Theorems.hex_94.hex_cf.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_occurrence_raw_to_slots
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (w0 w1 : ℝ) :
    (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) ≤
      (27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        ∑ r : Fin 5, scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j
          (w0 - w1, w0 + w1) r := by
  let S : ℝ := ∑ r : Fin 5,
    scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j (w0 - w1, w0 + w1) r
  have hraw := scratch_caseTwo_occurrence_raw_to_slots γ hkn ι i j hnegative
    P hP q hqmem w0 w1
  have hseq : SpacedSequence (scratch_caseTwoLambda γ ι i) :=
    scratch_caseTwoLambda_spaced γ ι i
  rcases hP.1 q hqmem with ⟨hq0, hq1⟩
  have hq : ∀ s : Fin 2, SpacedSequence (q.1 s) := by
    intro s
    fin_cases s
    · exact hq0.1
    · exact hq1.1
  have hS : 0 ≤ S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro r _
    exact scratch_caseTwoSlotTerm_nonneg (scratch_caseTwoLambda γ ι i) hseq q hq j
      (w0 - w1, w0 + w1) r
  have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 3 := by
    rw [show C_standardBumpPropertiesTilde 0 3 = (2 : ℝ) ^ (33 : ℕ) by
      norm_num [C_standardBumpPropertiesTilde]]
    positivity
  have hfour : 0 ≤ C_fourScaleGaussianKernel 3 := by
    have hgauss : 0 ≤ max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 3) :=
      (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
    have hsecond : 0 ≤ max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 3) :=
      (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
    unfold C_fourScaleGaussianKernel C_smoothDecay2
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgauss)
      (mul_nonneg (by positivity) hsecond)
  have htri : 0 ≤ C_bumpTriangle 1 1 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, Real.rpow_natCast]
  have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
  have hK : 0 ≤ C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
      C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by positivity
  have hloss := scratch_caseTwo_negative_loss γ ι hnegative
  have hcoef :
      9 * ((3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
        C_fourScaleGaussianKernel 3) * (2 : ℝ) ^ (ι.1.1 + 1) *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 ≤
      (27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) := by
    calc
      9 * ((3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
          C_fourScaleGaussianKernel 3) * (2 : ℝ) ^ (ι.1.1 + 1) *
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 =
          (9 * (3 / 2 : ℝ) *
            (C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
              C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2)) *
            (2 : ℝ) ^ (ι.1.1 + 1) := by ring
      _ ≤ (9 * (3 / 2 : ℝ) *
            (C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
              C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2)) *
            (2 * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hloss (by positivity)
      _ = _ := by ring
  calc
    (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) ≤
        (9 * ((3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
          C_fourScaleGaussianKernel 3) * (2 : ℝ) ^ (ι.1.1 + 1) *
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) * S := by
      simpa [S] using hraw
    _ ≤ ((27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) * S :=
      mul_le_mul_of_nonneg_right hcoef hS
    _ = _ := by rfl
end Auto.aux_caseTwo.ScratchCase2Cohesive
