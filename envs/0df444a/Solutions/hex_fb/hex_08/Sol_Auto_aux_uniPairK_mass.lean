-- Prove2me | solution 1 for Auto.aux_uniPairK_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:23:43.410952+00:00
-- url     : https://prove2.me/submissions/6d27550e-7cf3-461f-8cf6-f158b02d271e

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
theorem _root_.solution : ∫ x : ℝ, aux_uniPairK x = 1 := by
  exact aux_uniPairKappa.integral_normed
end Auto
