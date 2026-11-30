-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_cast_iterated_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:21.589928+00:00
-- url     : https://prove2.me/submissions/02e6b363-c1c0-44b0-827d-2a13c2841215

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b5.hex_26.Thm_Auto_aux_leftBumpOneShortTwo_annulus_abs_upper

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ)
    (hxi : xi ∈ aux_frequencyAnnulus) (m : ℕ) (hm : m ≤ 2) :
    ‖iteratedDeriv m (fun y : ℝ => (y : ℂ)) xi‖ ≤ 1 := by
  have habs := aux_leftBumpOneShortTwo_annulus_abs_upper hxi
  interval_cases m
  · rw [iteratedDeriv_zero, Complex.norm_real, Real.norm_eq_abs]
    exact habs
  · rw [iteratedDeriv_one]
    have hcast : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 xi := by
      simpa using
        (hasDerivAt_const xi Complex.ofRealCLM).clm_apply (hasDerivAt_id xi)
    rw [hcast.deriv]
    norm_num
  · rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_one]
    have hcastfun : deriv (fun y : ℝ => (y : ℂ)) = fun _ : ℝ => (1 : ℂ) := by
      funext y
      have hcast : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
        simpa using
          (hasDerivAt_const y Complex.ofRealCLM).clm_apply (hasDerivAt_id y)
      exact hcast.deriv
    rw [hcastfun]
    simp
end Auto
