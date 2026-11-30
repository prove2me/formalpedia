-- Prove2me | solution 1 for Auto.aux_uniPair_profiles_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:24.595489+00:00
-- url     : https://prove2.me/submissions/b017cf13-50af-483d-a958-05d53c3af8e8

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_9c.hex_e7.Thm_Auto_aux_uniPairProfile_smooth
public import Theorems.hex_2b.hex_f6.Thm_Auto_aux_uniPairProfile_deriv_bound
public import Theorems.hex_82.hex_ec.Thm_Auto_aux_uniPairTrig_profiles_complex_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (hm : m ≤ 3) (x : ℝ) :
    ‖iteratedDeriv m aux_uniPairA x‖ ≤ C_uniPair ∧
      ‖iteratedDeriv m aux_uniPairB x‖ ≤ C_uniPair := by
  have hprofile4 : ContDiff ℝ 4 aux_uniPairProfile := by
    apply aux_uniPairProfile_smooth.of_le
    exact WithTop.coe_le_coe.mpr (show (4 : ℕ∞) ≤ ⊤ by exact le_top)
  have hprofile1 : ∀ y : ℝ, ‖iteratedDeriv 1 aux_uniPairProfile y‖ ≤ 8 := by
    intro y
    have h := aux_uniPairProfile_deriv_bound 1 (by norm_num) (by norm_num) y
    norm_num at h
    simpa [Real.norm_eq_abs] using h
  have hprofile2 : ∀ y : ℝ, ‖iteratedDeriv 2 aux_uniPairProfile y‖ ≤ 128 := by
    intro y
    have h := aux_uniPairProfile_deriv_bound 2 (by norm_num) (by norm_num) y
    norm_num at h
    simpa [Real.norm_eq_abs] using h
  have hprofile3 : ∀ y : ℝ, ‖iteratedDeriv 3 aux_uniPairProfile y‖ ≤ 4096 := by
    intro y
    have h := aux_uniPairProfile_deriv_bound 3 (by norm_num) (by norm_num) y
    norm_num at h
    simpa [Real.norm_eq_abs] using h
  have hmain := aux_uniPairTrig.profiles_complex_deriv_bound hprofile4 hprofile1 hprofile2
    hprofile3 m hm x
  have hAeq : (fun y => (aux_uniPairTrig.A aux_uniPairProfile y : ℂ)) = aux_uniPairA := by
    rfl
  have hBeq : (fun y => (aux_uniPairTrig.B aux_uniPairProfile y : ℂ)) = aux_uniPairB := by
    rfl
  rw [hAeq, hBeq] at hmain
  simpa [C_uniPair] using hmain
end Auto
