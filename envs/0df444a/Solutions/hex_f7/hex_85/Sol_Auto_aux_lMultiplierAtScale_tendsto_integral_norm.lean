-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_tendsto_integral_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:12.152393+00:00
-- url     : https://prove2.me/submissions/a6d06360-07a6-4e6c-bfbb-cc9767d0e145

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_a1.hex_af.Thm_Auto_aux_shear_difference_integral_tendsto
public import Theorems.hex_8e.hex_45.Thm_Auto_aux_lMultiplierAtScale_error_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {f : RealPlane → ℝ} (hf : MemW0 f) :
    Tendsto (fun t : ℝ => ∫ v : RealPlane,
      |(∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (aux_shear_difference_integral_tendsto hf)
  · filter_upwards [] with t
    exact integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact aux_lMultiplierAtScale_error_le hf t ht
end Auto
