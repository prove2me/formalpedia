-- Prove2me | solution 1 for Auto.aux_mainBumpOne_T_fourier_support_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:26.574146+00:00
-- url     : https://prove2.me/submissions/a3608bf0-b209-45ad-b28b-b240b28046e4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_fe.hex_3d.Thm_Auto_aux_mainBumpOne_T_fourier_formula
public import Theorems.hex_41.hex_67.Thm_Auto_aux_mainBumpOne_deriv_eq_zero_of_eq_one_on_Icc
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) :
    Function.support
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ))) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) := by
  intro xi hxi
  have hne : FourierTransform.fourier
      (fun x : ℝ ↦
        (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ)) xi ≠ 0 :=
    Function.mem_support.mp hxi
  rw [Auto.aux_annulusOne]
  constructor
  · by_contra hnot
    push Not at hnot
    have hsmall : |xi| < 1 / 2 := by
      norm_num at hnot
      linarith
    have hderiv : deriv
        (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) xi = 0 := by
      apply aux_mainBumpOne_deriv_eq_zero_of_eq_one_on_Icc _ xi hsmall
      intro y hy
      exact hwin.2.2.2.1 y hy
    have hformula := aux_mainBumpOne_T_fourier_formula phi 0 xi
    apply hne
    simpa [iteratedDeriv_zero, hderiv] using hformula
  · by_contra hnot
    push Not at hnot
    have hlarge : 4 < |xi| := by norm_num at hnot ⊢; exact hnot
    have hout : xi ∉ Set.Icc (-1 : ℝ) 1 := by
      intro hmem
      have habs : |xi| ≤ 1 := abs_le.mpr hmem
      linarith
    have hderivSupp : Function.support
        (iteratedDeriv 1 (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ)))) ⊆
        Set.Icc (-1 : ℝ) 1 := by
      have htsupp : tsupport
          (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) ⊆ Set.Icc (-1 : ℝ) 1 :=
        closure_minimal hwin.2.2.1 isClosed_Icc
      exact (subset_tsupport _).trans
        ((Auto.aux_tsupport_iteratedDeriv_subset _ 1).trans
          htsupp)
    have hderiv' : iteratedDeriv 1
        (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) xi = 0 := by
      apply Function.notMem_support.mp
      intro hsupp
      exact hout (hderivSupp hsupp)
    have hderiv : deriv
        (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) xi = 0 := by
      simpa only [iteratedDeriv_one] using hderiv'
    have hformula := aux_mainBumpOne_T_fourier_formula phi 0 xi
    apply hne
    simpa [iteratedDeriv_zero, hderiv] using hformula
end Auto
