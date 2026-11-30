-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_primitive_times_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:00.566106+00:00
-- url     : https://prove2.me/submissions/407fb689-e054-431a-8692-10cbe6032950

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c6.hex_4c.Thm_Auto_aux_caseTwo_scratch_scale_mul_scaledBracketBump_le_one
public import Theorems.hex_5d.hex_bf.Thm_Auto_aux_caseTwo_scratch_integrable_mul_of_continuous_bound
public import Theorems.hex_d8.hex_d0.Thm_Auto_aux_caseTwo_scratch_cumulativeIic_hasDerivAt_outer

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    {rho K : ℝ → ℝ} {A s : ℝ} (hcont : Continuous rho) (hrho : Integrable rho)
    (hA : 0 ≤ A) (hs : 0 < s)
    (hprimitiveBound : ∀ p : ℝ,
      |∫ q : ℝ in Set.Iic p, rho q| ≤ A * s * scaledBracketBump 2 s p)
    (hK : Integrable K) :
    Integrable (fun p : ℝ => (∫ q : ℝ in Set.Iic p, rho q) * K p) := by
  let R : ℝ → ℝ := fun p => ∫ q : ℝ in Set.Iic p, rho q
  have hRcont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (scratch_cumulativeIic_hasDerivAt_outer hcont hrho p).continuousAt
  have hRbound (p : ℝ) : |R p| ≤ A := by
    calc
      |R p| ≤ A * s * scaledBracketBump 2 s p := hprimitiveBound p
      _ = A * (s * scaledBracketBump 2 s p) := by ring
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left
        (scratch_scale_mul_scaledBracketBump_le_one 2 s p hs) hA
      _ = A := by ring
  simpa [R] using scratch_integrable_mul_of_continuous_bound hRcont hA hRbound hK
end Auto.aux_caseTwo
