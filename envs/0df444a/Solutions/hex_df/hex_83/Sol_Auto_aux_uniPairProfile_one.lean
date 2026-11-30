-- Prove2me | solution 1 for Auto.aux_uniPairProfile_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:43:08.87302+00:00
-- url     : https://prove2.me/submissions/5860f3c9-8508-476e-a0cd-ae09d907564e

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_e4.hex_af.Thm_Auto_aux_uniPairK_support
public import Theorems.hex_fb.hex_08.Thm_Auto_aux_uniPairK_mass
public import Theorems.hex_0f.hex_d4.Thm_Auto_aux_standardBumpConvolution_eq_one_on
public import Theorems.hex_72.hex_13.Thm_Auto_aux_standardBumpFiniteDensity_eq_one_on_stated


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ)
    (hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) : aux_uniPairProfile x = 1 := by
  apply aux_standardBumpConvolution_eq_one_on aux_uniPairDensity aux_uniPairK
    (-(1 / 2 : ℝ) - 1 / 64) (1 / 2 + 1 / 64) (1 / 64) x
  · exact aux_uniPairK_support
  · exact aux_uniPairK_mass
  · intro z hz
    apply aux_standardBumpFiniteDensity_eq_one_on_stated 4 z
    norm_num at hz ⊢
    exact hz
  · constructor <;> linarith [hx.1, hx.2]
end Auto
