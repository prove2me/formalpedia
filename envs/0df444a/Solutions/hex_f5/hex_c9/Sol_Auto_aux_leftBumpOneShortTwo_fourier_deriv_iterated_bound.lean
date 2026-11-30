-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_fourier_deriv_iterated_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:04.921079+00:00
-- url     : https://prove2.me/submissions/c4fd7c3f-e63a-464e-8af7-098361befcf6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b4.hex_7a.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m ≤ 2) (xi : ℝ) :
    ‖iteratedDeriv m (deriv (aux_leftBumpOneShortTwo_fourier b)) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by
  interval_cases m
  · rw [iteratedDeriv_zero, ← iteratedDeriv_one]
    exact aux_leftBumpOneShortTwo_fourier_deriv_bound b 1 (by norm_num) xi
  · rw [iteratedDeriv_one]
    have heq :
        iteratedDeriv 2 (aux_leftBumpOneShortTwo_fourier b) =
          deriv (deriv (aux_leftBumpOneShortTwo_fourier b)) := by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [← heq]
    exact aux_leftBumpOneShortTwo_fourier_deriv_bound b 2 (by norm_num) xi
  · have heq : iteratedDeriv 3 (aux_leftBumpOneShortTwo_fourier b) =
        deriv (deriv (deriv (aux_leftBumpOneShortTwo_fourier b))) := by
      rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ,
        show iteratedDeriv 2 (aux_leftBumpOneShortTwo_fourier b) =
            deriv (deriv (aux_leftBumpOneShortTwo_fourier b)) by
          rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
            iteratedDeriv_one]]
    rw [show iteratedDeriv 2 (deriv (aux_leftBumpOneShortTwo_fourier b)) =
        deriv (deriv (deriv (aux_leftBumpOneShortTwo_fourier b))) by
          rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
            iteratedDeriv_one], ← heq]
    exact aux_leftBumpOneShortTwo_fourier_deriv_bound b 3 (by norm_num) xi
end Auto
