-- Prove2me | solution 1 for Auto.lMultiplierAtScale_tendsto_hMultiplier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:10.438249+00:00
-- url     : https://prove2.me/submissions/79db1df9-9a08-4e0c-b7d5-711b1b517fe3

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_9a.hex_d8.Thm_Auto_lMultiplierAtScale_memDoubleSequence
public import Theorems.hex_f7.hex_85.Thm_Auto_aux_lMultiplierAtScale_tendsto_integral_norm
public import Theorems.hex_b1.hex_83.Thm_Auto_aux_eLpNorm_one_le_of_integral_norm_le
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun t : ℝ =>
      eLpNorm (lMultiplierAtScale γ t i j - hMultiplier γ i j) 1 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hOuter : Tendsto (fun t : ℝ => ∫ v : RealPlane,
      |lMultiplierAtScale γ t i j v - hMultiplier γ i j v|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [lMultiplierAtScale] using
      (aux_lMultiplierAtScale_tendsto_integral_norm
        (hMultiplier_memDoubleSequence γ i j))
  have hOuter' : Tendsto (fun t : ℝ => ENNReal.ofReal
      (∫ v : RealPlane, |lMultiplierAtScale γ t i j v - hMultiplier γ i j v|))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hOuter
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) hOuter'
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hL : Integrable (lMultiplierAtScale γ t i j) :=
      Auto.aux_memW0_integrable_of_addHaar
        (lMultiplierAtScale_memDoubleSequence γ ht i j)
    have hH : Integrable (hMultiplier γ i j) :=
      Auto.aux_memW0_integrable_of_addHaar
        (hMultiplier_memDoubleSequence γ i j)
    refine aux_eLpNorm_one_le_of_integral_norm_le (hL.sub hH) ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    exact le_rfl
end Auto
