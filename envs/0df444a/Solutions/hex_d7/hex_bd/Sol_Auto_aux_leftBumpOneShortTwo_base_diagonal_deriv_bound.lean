-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_base_diagonal_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:01.476796+00:00
-- url     : https://prove2.me/submissions/fab4b0c4-d59e-4ec5-ab1a-e6ebd1abcfaa

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_5b.hex_ae.Thm_Auto_aux_leftBumpOneShort_pair_logIntegral_deriv_bound
public import Theorems.hex_53.hex_f8.Thm_Auto_aux_leftBumpOneShortTwo_amplitude_contDiff
public import Theorems.hex_8a.hex_6a.Thm_Auto_aux_leftBumpOneShortTwo_amplitude_deriv_bound
public import Theorems.hex_6e.hex_c3.Thm_Auto_aux_leftBumpOneShortTwo_integralFct_plane_diagonal_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => integralFctKernel
          (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
          (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤
      8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2 := by
  let A : ℝ → ℂ := aux_leftBumpOneShortTwo_amplitude b k
  have hA : ContDiff ℝ 2 A := aux_leftBumpOneShortTwo_amplitude_contDiff b k
  have hC : 0 ≤ 64 * ((2 : ℝ) ^ 14 * C_uniPair) := by
    norm_num [C_uniPair]
  have hAbound : ∀ r : ℕ, r ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv r A x‖ ≤ 64 * ((2 : ℝ) ^ 14 * C_uniPair) := by
    intro r hr x
    simpa [A] using aux_leftBumpOneShortTwo_amplitude_deriv_bound b k hk r (by omega) x
  have hlog := aux_leftBumpOneShort_pair_logIntegral_deriv_bound A hA
    (64 * ((2 : ℝ) ^ 14 * C_uniPair)) hC hAbound m hm z
  have hformula :
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => integralFctKernel
          (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
          (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) =
      fun x => ∫ t : ℝ in Icc (1 : ℝ) 2,
        A (t * x) * A (-(t * x)) * ((t⁻¹ : ℝ) : ℂ) := by
    funext x
    simpa [A] using aux_leftBumpOneShortTwo_integralFct_plane_diagonal_eq b k x
  rw [hformula]
  exact hlog
end Auto
