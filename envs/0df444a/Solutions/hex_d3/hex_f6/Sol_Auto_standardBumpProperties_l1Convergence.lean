-- Prove2me | solution 1 for Auto.standardBumpProperties_l1Convergence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:54:24.219062+00:00
-- url     : https://prove2.me/submissions/baaed4a8-e833-4f11-aee0-d2e57b3f4867

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_40.hex_0e.Thm_Auto_aux_standardBumpFinite_succ_abs_le_majorant
public import Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite
public import Theorems.hex_ed.hex_e5.Thm_Auto_aux_standardBumpFinite_tendsto

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Tendsto (fun n : ℕ => eLpNorm (standardBumpFinite n - standardBump) 1 volume)
      atTop (nhds 0) := by
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (standardBumpFinite (n + 1)) volume := fun n =>
    (aux_continuous_standardBumpFinite _).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ x : ℝ ∂volume,
      ‖standardBumpFinite (n + 1) x‖ ≤ 24 * (1 + x ^ 2)⁻¹ := by
    intro n
    filter_upwards [] with x
    exact (aux_standardBumpFinite_succ_abs_le_majorant n x).trans
      (by
        apply mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 24)
        positivity)
  have hpoint : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ => standardBumpFinite (n + 1) x)
        atTop (nhds (standardBump x)) := by
    filter_upwards [] with x
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 (aux_standardBumpFinite_tendsto x)
  have h := tendsto_lintegral_norm_of_dominated_convergence hmeas
      ((integrable_inv_one_add_sq.const_mul 24).hasFiniteIntegral) hbound hpoint
  simpa only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply,
    ← ofReal_norm] using h
end Auto
