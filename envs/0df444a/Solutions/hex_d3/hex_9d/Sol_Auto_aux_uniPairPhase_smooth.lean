-- Prove2me | solution 1 for Auto.aux_uniPairPhase_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:45:04.350949+00:00
-- url     : https://prove2.me/submissions/a3501c52-7764-4afa-b51a-f76f1591f983

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_9c.hex_e7.Thm_Auto_aux_uniPairProfile_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairPhase := by
  unfold aux_uniPairPhase
  exact contDiff_const.mul (contDiff_const.sub aux_uniPairProfile_smooth)
end Auto
