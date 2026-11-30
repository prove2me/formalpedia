-- Prove2me | solution 1 for Auto.aux_integrable_lMultiplierAtScale_integrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:50.646135+00:00
-- url     : https://prove2.me/submissions/bb2c32a2-6187-444c-b612-45dde3ff88ad

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_d7.hex_48.Thm_Auto_aux_hMultiplier_diagonal_translate_integrable
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_2c.hex_ee.Thm_Auto_aux_standardBump_abs_le_threeHalves


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ => hMultiplier γ i j (v.1 - p, v.2 - p) *
      standardBumpRescale t p) := by
  have hH := aux_hMultiplier_diagonal_translate_integrable γ i j v
  have hphi : MemW0 (standardBumpRescale t) := aux_standardBumpRescale_memW0 ht
  have hmeas : AEStronglyMeasurable (standardBumpRescale t) volume :=
    hphi.aux_continuous.aestronglyMeasurable
  have hbound : ∀ p : ℝ, ‖standardBumpRescale t p‖ ≤ t⁻¹ * (3 / 2) := by
    intro p
    rw [standardBumpRescale, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_left (aux_standardBump_abs_le_threeHalves _) (inv_nonneg.mpr ht.le)
  exact hH.mul_bdd hmeas (Filter.Eventually.of_forall hbound)
end Auto
