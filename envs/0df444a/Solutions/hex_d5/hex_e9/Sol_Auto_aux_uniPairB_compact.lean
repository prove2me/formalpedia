-- Prove2me | solution 1 for Auto.aux_uniPairB_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:00:54.780012+00:00
-- url     : https://prove2.me/submissions/c06b9a6a-da63-4cd5-a273-80b04f196426

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_c8.hex_57.Thm_Auto_aux_uniPairB_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : HasCompactSupport aux_uniPairB := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc aux_uniPairB_support
end Auto
