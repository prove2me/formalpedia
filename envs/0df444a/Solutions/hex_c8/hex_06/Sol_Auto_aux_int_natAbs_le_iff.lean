-- Prove2me | solution 1 for Auto.aux_int_natAbs_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:47:13.823638+00:00
-- url     : https://prove2.me/submissions/6c6d1064-df6e-480c-a743-18a6716d64e4

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (z : ℤ) (N : ℕ) :
    z.natAbs ≤ N ↔ (-(N : ℤ) ≤ z ∧ z ≤ N) := by
  rw [← Int.ofNat_le]
  simpa only [Int.natCast_natAbs] using (abs_le (a := z) (b := (N : ℤ)))
end Auto
