-- Prove2me | solution 1 for Auto.sMultiplier_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:26.123621+00:00
-- url     : https://prove2.me/submissions/27c7c7ed-a5c5-4f50-be24-a59e6c82c5b1

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    MemW0 (sMultiplier γ i j) := by
  unfold sMultiplier
  split_ifs with h
  · apply squareRootGaussianDifference_memW0
  · apply squareRootGaussianDifference_memW0
end Auto
