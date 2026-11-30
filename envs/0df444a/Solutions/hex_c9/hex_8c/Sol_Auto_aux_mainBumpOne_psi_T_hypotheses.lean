-- Prove2me | solution 1 for Auto.aux_mainBumpOne_psi_T_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:00.00282+00:00
-- url     : https://prove2.me/submissions/d78eead3-2eea-42d0-bfce-24c536a9f474

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_cd.hex_fa.Thm_Auto_aux_mainBumpOne_T_fourier_support_window
public import Theorems.hex_e6.hex_b3.Thm_Auto_aux_mainBumpOne_T_fourier_deriv_bound_window
public import Theorems.hex_4d.hex_00.Thm_Auto_aux_mainBumpOne_psi_T_fourier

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
    aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_sd_T
        (fun x ↦ aux_mainBumpOne_psi phi x)) := by
  let c : ℝ := 3 * C_uniPair
  have hc : 0 < c := by
    dsimp [c]
    norm_num [C_uniPair]
  constructor
  · intro xi hxi
    have hne := Function.mem_support.mp hxi
    rw [aux_mainBumpOne_psi_T_fourier] at hne
    have hrawne : FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ)) xi ≠ 0 :=
      (mul_ne_zero_iff.mp hne).2
    exact aux_mainBumpOne_T_fourier_support_window phi hwin
      (Function.mem_support.mpr hrawne)
  · intro m hm xi
    change ‖iteratedDeriv m
      (fun z : ℝ => FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T
          (fun y ↦ aux_mainBumpOne_psi phi y) x : ℂ)) z) xi‖ ≤ 1
    have hformula :
        (fun z : ℝ => FourierTransform.fourier (fun x : ℝ ↦
          (Auto.aux_sd_T
            (fun y ↦ aux_mainBumpOne_psi phi y) x : ℂ)) z) =
          fun z => (((3 * C_uniPair)⁻¹ : ℝ) : ℂ) *
            FourierTransform.fourier (fun x : ℝ ↦
              (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ)) z := by
      funext z
      exact aux_mainBumpOne_psi_T_fourier phi z
    rw [hformula, iteratedDeriv_const_mul_field]
    have hraw := aux_mainBumpOne_T_fourier_deriv_bound_window phi hwin m hm xi
    change ‖(((3 * C_uniPair)⁻¹ : ℝ) : ℂ) * iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ))) xi‖ ≤ 1
    calc
      ‖(((3 * C_uniPair)⁻¹ : ℝ) : ℂ) * iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦
            (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ))) xi‖ =
          (3 * C_uniPair)⁻¹ * ‖iteratedDeriv m
            (FourierTransform.fourier (fun x : ℝ ↦
              (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ))) xi‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      _ ≤ (3 * C_uniPair)⁻¹ * (3 * C_uniPair) := by
            exact mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hc.le)
      _ = 1 := by norm_num [C_uniPair]
end Auto
