-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_T_fourier_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:50.293814+00:00
-- url     : https://prove2.me/submissions/c2dc2fc8-b254-44bf-b6da-e23801319fc2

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
public import Theorems.hex_d4.hex_c3.Thm_Auto_phiThreeSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) (m : ℕ) (xi : ℝ) :
    iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T
          (windowBasedBumpFunctions.phiThree b k) x : ℂ))) xi =
      - ((m : ℂ) * iteratedDeriv m
            (FourierTransform.fourier
              (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi +
          (xi : ℂ) * iteratedDeriv (m + 1)
            (FourierTransform.fourier
              (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi) := by
  simpa only [phiThreeSchwartz_apply] using
    aux_mainBumpOne_T_fourier_formula (phiThreeSchwartz b k) m xi
end Auto
