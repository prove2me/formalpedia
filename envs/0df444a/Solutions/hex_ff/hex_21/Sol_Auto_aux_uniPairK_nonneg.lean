-- Prove2me | solution 1 for Auto.aux_uniPairK_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:18:58.339143+00:00
-- url     : https://prove2.me/submissions/0b37493b-2868-4836-b355-aa867e5277b0

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : 0 ≤ aux_uniPairK x := by
  exact aux_uniPairKappa.nonneg_normed x
end Auto
