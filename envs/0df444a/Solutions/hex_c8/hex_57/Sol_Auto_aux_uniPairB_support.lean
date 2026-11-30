-- Prove2me | solution 1 for Auto.aux_uniPairB_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:54:49.563138+00:00
-- url     : https://prove2.me/submissions/a6b0893d-dd75-40fb-b90c-c00b88bf6c28

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_da.hex_a1.Thm_Auto_aux_uniPairProfile_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : Function.support aux_uniPairB ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro x hx
  by_contra hnot
  have hprofile : aux_uniPairProfile x = 0 := by
    by_contra hne
    exact hnot (aux_uniPairProfile_support hne)
  have hphase : aux_uniPairPhase x = Real.pi / 2 := by
    rw [aux_uniPairPhase, hprofile]
    ring
  simp only [Function.mem_support, aux_uniPairB] at hx
  norm_cast at hx
  rw [aux_uniPairBReal, hphase, Real.sin_pi_div_two] at hx
  norm_num at hx
end Auto
