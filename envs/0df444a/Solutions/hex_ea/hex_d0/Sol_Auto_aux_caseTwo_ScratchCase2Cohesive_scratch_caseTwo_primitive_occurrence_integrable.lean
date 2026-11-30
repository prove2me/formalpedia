-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_primitive_occurrence_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:35.059015+00:00
-- url     : https://prove2.me/submissions/85a938c6-3119-43da-8aca-9410afc04184

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_7a.hex_84.Thm_Auto_aux_kernelBracketProduct_nonneg
public import Theorems.hex_0d.hex_60.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_weighted_kernel_integrable
public import Theorems.hex_10.hex_bc.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_kernel_continuous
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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lam A : ℝ) (R : ℝ → ℝ)
    (hq0 : SpacedSequence (q.1 0)) (hq1 : SpacedSequence (q.1 1))
    (hlam : 0 < lam) (hA : 0 ≤ A) (hRcont : Continuous R)
    (hR : ∀ p : ℝ, |R p| ≤ A * lam * scaledBracketBump 2 lam p) :
    Integrable (fun p : ℝ => |R p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) := by
  let κ : ℝ := (q.1 0 j)⁻¹ + (q.1 1 j)⁻¹
  let K : ℝ → ℝ := fun p =>
    aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)
  have ht0 : 0 < q.1 0 j := (hq0 j).1
  have ht1 : 0 < q.1 1 j := (hq1 j).1
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    positivity
  have hK (p : ℝ) : 0 ≤ K p := by
    dsimp [K]
    exact aux_kernelBracketProduct_nonneg q (by
      intro r
      fin_cases r
      · exact hq0
      · exact hq1) j _
  have hbase : Integrable (fun p : ℝ => scaledBracketBump 2 lam p * K p) := by
    dsimp [K]
    exact scratch_caseTwo_weighted_kernel_integrable q j w0 w1 lam hq0 hq1 hlam
  have hKcont : Continuous K := by
    dsimp [K]
    exact scratch_caseTwo_kernel_continuous q j w0 w1
  have htargetMeas : AEStronglyMeasurable (fun p : ℝ => |R p| * (κ * K p)) :=
    hRcont.abs.aestronglyMeasurable.mul
      (continuous_const.mul hKcont).aestronglyMeasurable
  have hmajor : Integrable (fun p : ℝ => A * lam * κ *
      (scaledBracketBump 2 lam p * K p)) := by
    simpa only [mul_assoc] using hbase.const_mul (A * lam * κ)
  refine hmajor.mono' htargetMeas ?_
  filter_upwards [] with p
  have hleft : 0 ≤ |R p| * (κ * K p) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg hκ (hK p))
  have hright : 0 ≤ A * lam * κ * (scaledBracketBump 2 lam p * K p) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hA hlam.le) hκ)
      (mul_nonneg (aux_scaledBracketBump_nonneg 2 hlam p) (hK p))
  rw [Real.norm_eq_abs, abs_of_nonneg hleft]
  calc
    |R p| * (κ * K p) ≤ (A * lam * scaledBracketBump 2 lam p) * (κ * K p) :=
      mul_le_mul_of_nonneg_right (hR p) (mul_nonneg hκ (hK p))
    _ = A * lam * κ * (scaledBracketBump 2 lam p * K p) := by ring
end Auto.aux_caseTwo.ScratchCase2Cohesive
