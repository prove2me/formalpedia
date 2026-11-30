-- Prove2me | solution 1 for Auto.aux_uniPairDensity_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:42:40.175175+00:00
-- url     : https://prove2.me/submissions/02890bfc-260a-474b-85cf-bf745e7e9c30

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_61.hex_85.Thm_Auto_aux_standardBumpFiniteDensity_support_stated


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution :
    Function.support aux_uniPairDensity ⊆
      Set.Icc (-1 + (1 / 64 : ℝ)) (1 - 1 / 64) := by
  intro x hx
  have h := aux_standardBumpFiniteDensity_support_stated 4 hx
  norm_num at h ⊢
  exact h
end Auto
