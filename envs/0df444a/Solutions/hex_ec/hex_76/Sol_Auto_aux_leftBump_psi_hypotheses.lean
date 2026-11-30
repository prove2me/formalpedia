-- Prove2me | solution 1 for Auto.aux_leftBump_psi_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:41.499351+00:00
-- url     : https://prove2.me/submissions/d1a88079-f7ca-4fd1-91c1-e967121f72c3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_59.hex_45.Thm_Auto_aux_mainAuxOne_fourier_real_const_mul
public import Theorems.hex_48.hex_ff.Thm_Auto_aux_mainBumpOne_T_cast_eq
public import Theorems.hex_5f.hex_41.Thm_Auto_aux_mainBumpOne_T_const_mul
public import Theorems.hex_05.hex_d8.Thm_Auto_aux_leftBump_psi_apply
public import Theorems.hex_b1.hex_10.Thm_Auto_aux_leftBump_psi_fourier
public import Theorems.hex_87.hex_a6.Thm_Auto_tThetaTildeFourier_deriv_bound
public import Theorems.hex_8b.hex_f0.Thm_Auto_thetaPrimitive
public import Theorems.hex_bf.hex_5a.Thm_Auto_thetaTildeFourier_deriv_bound
public import Theorems.hex_10.hex_10.Thm_Auto_thetaTildeSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    aux_mainAuxiliaryTwoHypotheses (aux_leftBump_psi b) := by
  let c : ℝ := (2 : ℝ) ^ 14 * C_uniPair
  have hc : 0 < c := by
    dsimp [c]
    norm_num [C_uniPair]
  constructor
  · constructor
    · intro xi hxi
      have hne := Function.mem_support.mp hxi
      rw [aux_leftBump_psi_fourier] at hne
      have hrawne : FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi ≠ 0 :=
        (mul_ne_zero_iff.mp hne).2
      have hprim := thetaPrimitive b 2 (by norm_num) (by norm_num [N_uniPair])
      exact hprim.1.2 (hprim.1.1 (Function.mem_support.mpr hrawne))
    · intro m hm xi
      change ‖iteratedDeriv m
        (fun z : ℝ => FourierTransform.fourier
          (fun x : ℝ => (aux_leftBump_psi b x : ℂ)) z) xi‖ ≤ 1
      have hformula :
          (fun z : ℝ => FourierTransform.fourier
            (fun x : ℝ => (aux_leftBump_psi b x : ℂ)) z) =
            fun z => ((c⁻¹ : ℝ) : ℂ) * FourierTransform.fourier
              (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) z := by
        funext z
        simpa [c] using aux_leftBump_psi_fourier b z
      rw [hformula, iteratedDeriv_const_mul_field]
      have hraw := thetaTildeFourier_deriv_bound b m (Nat.le_of_lt hm) xi
      change ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
        (FourierTransform.fourier
          (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi‖ ≤ 1
      calc
        ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
            (FourierTransform.fourier
              (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi‖ =
            c⁻¹ * ‖iteratedDeriv m
              (FourierTransform.fourier
                (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hc)]
        _ ≤ c⁻¹ * c :=
          mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hc.le)
        _ = 1 := by field_simp [hc.ne']
  · intro m hm xi
    have hsmooth : ContDiff ℝ 1 (fun y : ℝ => aux_leftBump_psi b y) :=
      (aux_leftBump_psi b).smooth 1
    rw [← aux_mainBumpOne_T_cast_eq _ hsmooth]
    change ‖iteratedDeriv m
      (fun z : ℝ => FourierTransform.fourier (fun x : ℝ =>
        (Auto.aux_sd_T
          (fun y => aux_leftBump_psi b y) x : ℂ)) z) xi‖ ≤ 1
    have hsmoothTheta : ContDiff ℝ 1
        (windowBasedBumpFunctions.thetaTilde b) := by
      have hfun : (fun x : ℝ => thetaTildeSchwartz b x) =
          windowBasedBumpFunctions.thetaTilde b := by
        funext x
        exact thetaTildeSchwartz_apply b x
      rw [← hfun]
      exact (thetaTildeSchwartz b).smooth 1
    have hformula :
        (fun z : ℝ => FourierTransform.fourier (fun x : ℝ =>
          (Auto.aux_sd_T
            (fun y => aux_leftBump_psi b y) x : ℂ)) z) =
          fun z => ((c⁻¹ : ℝ) : ℂ) * FourierTransform.fourier
            (fun x : ℝ => (Auto.aux_sd_T
              (windowBasedBumpFunctions.thetaTilde b) x : ℂ)) z := by
      funext z
      rw [show (fun y : ℝ => aux_leftBump_psi b y) =
          fun y => c⁻¹ * windowBasedBumpFunctions.thetaTilde b y by
            funext y
            simpa [c] using aux_leftBump_psi_apply b y,
        aux_mainBumpOne_T_const_mul c⁻¹ (windowBasedBumpFunctions.thetaTilde b) hsmoothTheta,
        aux_mainAuxOne_fourier_real_const_mul]
    rw [hformula, iteratedDeriv_const_mul_field]
    have hraw := tThetaTildeFourier_deriv_bound b m hm xi
    change ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ =>
        (Auto.aux_sd_T
          (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) xi‖ ≤ 1
    calc
      ‖((c⁻¹ : ℝ) : ℂ) * iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ =>
            (Auto.aux_sd_T
              (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) xi‖ =
          c⁻¹ * ‖iteratedDeriv m
            (FourierTransform.fourier (fun x : ℝ =>
              (Auto.aux_sd_T
                (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) xi‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hc)]
      _ ≤ c⁻¹ * c :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hc.le)
      _ = 1 := by field_simp [hc.ne']
end Auto
