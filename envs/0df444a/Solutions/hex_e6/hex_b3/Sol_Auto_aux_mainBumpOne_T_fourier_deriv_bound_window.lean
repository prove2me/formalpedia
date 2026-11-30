-- Prove2me | solution 1 for Auto.aux_mainBumpOne_T_fourier_deriv_bound_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:43.14106+00:00
-- url     : https://prove2.me/submissions/0a3f2ed5-74d1-4e22-a12a-18e431301b4f

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_70.hex_bb.Thm_Auto_aux_mainBumpOneLongOne_window_profile_deriv_bound
public import Theorems.hex_fe.hex_3d.Thm_Auto_aux_mainBumpOne_T_fourier_formula
public import Theorems.hex_5b.hex_9c.Thm_Auto_aux_mainBumpOne_window_profile_deriv_zero_outside

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow C_uniPair N_uniPair phi)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ))) xi‖ ≤
      3 * C_uniPair := by
  let F : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))
  have hmle : m ≤ 2 := by omega
  have hmN : m ≤ N_uniPair := by simpa [N_uniPair] using Nat.le_of_lt hm
  have hm1N : m + 1 ≤ N_uniPair := by
    simpa [N_uniPair] using Nat.succ_le_of_lt hm
  have h0 : ‖iteratedDeriv m F xi‖ ≤ C_uniPair :=
    aux_mainBumpOneLongOne_window_profile_deriv_bound C_uniPair N_uniPair phi hwin m hmN xi
  have h1 : ‖iteratedDeriv (m + 1) F xi‖ ≤ C_uniPair :=
    aux_mainBumpOneLongOne_window_profile_deriv_bound C_uniPair N_uniPair phi hwin
      (m + 1) hm1N xi
  rw [aux_mainBumpOne_T_fourier_formula phi m xi]
  rw [norm_neg]
  change ‖(m : ℂ) * iteratedDeriv m F xi +
      (xi : ℂ) * iteratedDeriv (m + 1) F xi‖ ≤ 3 * C_uniPair
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · have habs : |xi| ≤ 1 := abs_le.mpr hxi
    calc
      ‖(m : ℂ) * iteratedDeriv m F xi +
          (xi : ℂ) * iteratedDeriv (m + 1) F xi‖ ≤
          ‖(m : ℂ) * iteratedDeriv m F xi‖ +
            ‖(xi : ℂ) * iteratedDeriv (m + 1) F xi‖ := norm_add_le _ _
      _ = (m : ℝ) * ‖iteratedDeriv m F xi‖ +
          |xi| * ‖iteratedDeriv (m + 1) F xi‖ := by
            rw [norm_mul, norm_mul, norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (m : ℝ) * C_uniPair + 1 * C_uniPair := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left h0 (by positivity)
            · calc
                |xi| * ‖iteratedDeriv (m + 1) F xi‖ ≤
                    1 * ‖iteratedDeriv (m + 1) F xi‖ := by gcongr
                _ ≤ 1 * C_uniPair := by gcongr
      _ ≤ 3 * C_uniPair := by
            have hC : 0 ≤ C_uniPair := by norm_num [C_uniPair]
            have hmreal : (m : ℝ) ≤ 2 := by exact_mod_cast hmle
            nlinarith
  · have hz0 : iteratedDeriv m F xi = 0 :=
      aux_mainBumpOne_window_profile_deriv_zero_outside phi hwin m xi hxi
    have hz1 : iteratedDeriv (m + 1) F xi = 0 :=
      aux_mainBumpOne_window_profile_deriv_zero_outside phi hwin (m + 1) xi hxi
    simpa [hz0, hz1] using
      (show (0 : ℝ) ≤ 3 * C_uniPair by norm_num [C_uniPair])
end Auto
