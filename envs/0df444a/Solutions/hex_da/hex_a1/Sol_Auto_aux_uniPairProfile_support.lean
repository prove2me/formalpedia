-- Prove2me | solution 1 for Auto.aux_uniPairProfile_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:47:41.19736+00:00
-- url     : https://prove2.me/submissions/f908ec9a-fec7-4550-bdfa-3c87d0877f1a

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_e4.hex_af.Thm_Auto_aux_uniPairK_support
public import Theorems.hex_dd.hex_1c.Thm_Auto_aux_uniPairDensity_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution :
    Function.support aux_uniPairProfile ⊆ Set.Icc (-1 : ℝ) 1 := by
  calc
    Function.support aux_uniPairProfile ⊆
        Function.support aux_uniPairDensity + Function.support aux_uniPairK := by
      exact MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)
    _ ⊆ Set.Icc (-1 + (1 / 64 : ℝ)) (1 - 1 / 64) +
        Set.Icc (-(1 / 64 : ℝ)) (1 / 64) :=
      Set.add_subset_add aux_uniPairDensity_support aux_uniPairK_support
    _ = Set.Icc (-1 : ℝ) 1 := by rw [Set.Icc_add_Icc] <;> norm_num
end Auto
