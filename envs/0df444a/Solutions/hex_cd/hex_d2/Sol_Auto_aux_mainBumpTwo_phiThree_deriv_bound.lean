-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:52.202547+00:00
-- url     : https://prove2.me/submissions/4f71ee3f-7fe0-4793-a278-e34152118340

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_95.hex_a6.Thm_Auto_aux_mainBumpTwo_phiThree_deriv_zero_outside
public import Theorems.hex_44.hex_5b.Thm_Auto_absDerivFourierPhiThreeLe


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m
      (FourierTransform.fourier
        (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi‖ ≤
      C_absDerivFourierTPhiThreeLe 2 := by
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · have habs : |xi| ≤ 1 := abs_le.mpr hxi
    calc
      ‖iteratedDeriv m
          (FourierTransform.fourier
            (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi‖ ≤
          C_absDerivFourierPhiThreeLe m :=
        absDerivFourierPhiThreeLe b m (by omega) k xi habs
      _ ≤ C_absDerivFourierTPhiThreeLe 2 := by
        interval_cases m <;>
          norm_num [C_absDerivFourierTPhiThreeLe, C_absDerivFourierPhiThreeLe,
            C_uniPair]
  · rw [aux_mainBumpTwo_phiThree_deriv_zero_outside b k m xi hxi]
    norm_num [C_absDerivFourierTPhiThreeLe, C_absDerivFourierPhiThreeLe,
      C_uniPair]
end Auto
