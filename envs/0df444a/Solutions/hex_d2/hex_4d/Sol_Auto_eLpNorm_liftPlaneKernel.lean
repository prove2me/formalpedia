-- Prove2me | solution 1 for Auto.eLpNorm_liftPlaneKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:00:20.44466+00:00
-- url     : https://prove2.me/submissions/528ed6cb-7897-4da4-9ecf-4f2a1659d671

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_6f.hex_f7.Thm_Auto_liftPlaneEquiv_measurePreserving

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (M : RealPlane → ℝ) (hM : MemW0 M) :
    eLpNorm (aux_liftPlaneKernel M) 1 volume = eLpNorm M 1 volume := by
  change eLpNorm (M ∘ liftPlaneEquiv) 1 volume = eLpNorm M 1 volume
  exact eLpNorm_comp_measurePreserving hM.1.aestronglyMeasurable
    liftPlaneEquiv_measurePreserving
end Auto
