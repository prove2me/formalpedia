-- Prove2me | solution 1 for Auto.aux_uniPairTrig.u_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:09:57.399798+00:00
-- url     : https://prove2.me/submissions/e2d1d9da-afc9-4c33-897f-bb8a37e9d674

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
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution {H : ℝ → ℝ} {n : ℕ∞} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (u H) := by
  unfold u
  fun_prop
end Auto.aux_uniPairTrig
