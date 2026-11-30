-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_primitive_occurrence_integrable_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:55.712327+00:00
-- url     : https://prove2.me/submissions/19d36993-776b-44a6-8996-0edbdd45a24a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_9a.hex_63.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoPrimitive_bound
public import Theorems.hex_10.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoPrimitive_continuous
public import Theorems.hex_ea.hex_d0.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_primitive_occurrence_integrable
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
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (v : RealPlane) :
    Integrable (fun p : ℝ => |scratch_caseTwoPrimitive γ hkn ι i j p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) := by
  let lam : ℝ := scratch_caseTwoLambda γ ι i j
  let A : ℝ := (3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
    C_fourScaleGaussianKernel 3
  let R : ℝ → ℝ := scratch_caseTwoPrimitive γ hkn ι i j
  let w0 : ℝ := (v.1 + v.2) / 2
  let w1 : ℝ := (v.2 - v.1) / 2
  rcases hP.1 q hqmem with ⟨hq0, hq1⟩
  have hlam : 0 < lam := by
    dsimp [lam, scratch_caseTwoLambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hA : 0 ≤ A := by
    dsimp [A]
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
    positivity
  have hRcont : Continuous R := by
    simpa [R] using scratch_caseTwoPrimitive_continuous γ hkn ι i j
  have hR (p : ℝ) : |R p| ≤ A * lam * scaledBracketBump 2 lam p := by
    simpa [R, A, lam] using scratch_caseTwoPrimitive_bound γ hkn ι i j hnegative p
  have hv : (w0 - w1, w0 + w1) = v := by
    ext <;> dsimp [w0, w1] <;> ring
  have hint := scratch_caseTwo_primitive_occurrence_integrable q j w0 w1 lam A R
    hq0.1 hq1.1 hlam hA hRcont hR
  have hv0 : w0 - w1 = v.1 := congrArg Prod.fst hv
  have hv1 : w0 + w1 = v.2 := congrArg Prod.snd hv
  simpa [R, hv0, hv1] using hint
end Auto.aux_caseTwo.ScratchCase2Cohesive
