-- Prove2me | solution 1 for Auto.aux_weighted_standardBump_translation_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:02.856687+00:00
-- url     : https://prove2.me/submissions/755e088e-8250-4587-bb03-457463a97676

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_97.hex_11.Thm_Auto_aux_standardBump_memW0
public import Theorems.hex_8a.hex_86.Thm_Auto_aux_w0_translation_tendsto_integral_norm_oneDim
public import Theorems.hex_a5.hex_8f.Thm_Auto_aux_standardBump_translation_integral_norm_le
public import Theorems.hex_4f.hex_fb.Thm_Auto_aux_w0_translation_integral_norm_continuous_oneDim

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (g : ℝ → ℝ) (hg : Integrable g) (hg_nonneg : ∀ q : ℝ, 0 ≤ g q) :
    Tendsto (fun t : ℝ => ∫ q : ℝ,
      (∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖) * g q)
      atTop (nhds 0) := by
  let ω : ℝ → ℝ := fun p => ∫ z : ℝ, ‖standardBump (z - p) - standardBump z‖
  have hωcont : Continuous ω := by
    exact aux_w0_translation_integral_norm_continuous_oneDim aux_standardBump_memW0
  have hω_zero : Tendsto ω (nhds 0) (nhds 0) := by
    simpa only [ω] using
      aux_w0_translation_tendsto_integral_norm_oneDim aux_standardBump_memW0
  let B : ℝ → ℝ := fun q => (2 * ∫ z : ℝ, ‖standardBump z‖) * g q
  have hB_int : Integrable B := by
    exact hg.const_mul _
  have hmeas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (fun q : ℝ => ω (q / t) * g q) := by
    filter_upwards [] with t
    have hdiv : Continuous (fun q : ℝ => q / t) := by fun_prop
    exact ((hωcont.comp hdiv).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ q : ℝ,
      ‖ω (q / t) * g q‖ ≤ B q := by
    filter_upwards [] with t
    filter_upwards [] with q
    have hω_nonneg : 0 ≤ ω (q / t) := by
      dsimp [ω]
      exact integral_nonneg fun _ => abs_nonneg _
    have hω_le : ω (q / t) ≤ 2 * ∫ z : ℝ, ‖standardBump z‖ := by
      dsimp [ω]
      exact aux_standardBump_translation_integral_norm_le _
    dsimp [B]
    rw [abs_of_nonneg (mul_nonneg hω_nonneg (hg_nonneg q))]
    exact mul_le_mul_of_nonneg_right hω_le (hg_nonneg q)
  have hlim : ∀ᵐ q : ℝ,
      Tendsto (fun t : ℝ => ω (q / t) * g q) atTop (nhds (0 : ℝ)) := by
    filter_upwards [] with q
    have harg : Tendsto (fun t : ℝ => q / t) atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => q) atTop (nhds q)).mul
          tendsto_inv_atTop_zero)
    simpa using (hω_zero.comp harg).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => g q) atTop (nhds (g q)))
  change Tendsto (fun t : ℝ => ∫ q : ℝ, ω (q / t) * g q) atTop (nhds 0)
  simpa using
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence B hmeas hbound hB_int hlim)
end Auto
