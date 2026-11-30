-- Prove2me | solution 1 for Auto.aux_shear_difference_pointwise_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:53.500846+00:00
-- url     : https://prove2.me/submissions/37bf7da7-5288-4bb3-b1f0-7e0dc9a8c626

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_50.hex_b9.Thm_Auto_aux_w0_translation_tendsto_integral_norm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {f : RealPlane → ℝ} (hf : MemW0 f) (q : ℝ) :
    Tendsto (fun t : ℝ =>
      ∫ v : RealPlane, ‖standardBump q *
        (f (v - q • (t, t)) - f v)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmap : Tendsto (fun t : ℝ => (q • (t, t) : RealPlane))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hq : Tendsto (fun t : ℝ => q * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      convert tendsto_const_nhds.mul ht using 1; simp
    change Tendsto (fun t : ℝ => (q * t, q * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, 0))
    rw [nhds_prod_eq]
    exact hq.prodMk hq
  have htrans := (aux_w0_translation_tendsto_integral_norm hf).comp hmap
  have hmul : Tendsto (fun t : ℝ => |standardBump q| *
      ∫ v : RealPlane, ‖f (v - q • (t, t)) - f v‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => |standardBump q|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds |standardBump q|)).mul htrans)
  simpa only [norm_mul, Real.norm_eq_abs, integral_const_mul] using hmul
end Auto
