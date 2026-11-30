-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_psi_T_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:34:15.424576+00:00
-- url     : https://prove2.me/submissions/dd95118a-0d3c-457b-aa8f-434d7506219b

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
public import Theorems.hex_5f.hex_41.Thm_Auto_aux_mainBumpOne_T_const_mul
public import Theorems.hex_7f.hex_ed.Thm_Auto_aux_mainBumpTwo_psi_apply
public import Theorems.hex_00.hex_09.Thm_Auto_aux_mainBumpTwo_phiThree_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦
      (Auto.aux_sd_T
        (fun y ↦ aux_mainBumpTwo_psi b k y) x : ℂ)) xi =
      (((C_absDerivFourierTPhiThreeLe 2)⁻¹ : ℝ) : ℂ) *
        FourierTransform.fourier (fun x : ℝ ↦
          (Auto.aux_sd_T
            (windowBasedBumpFunctions.phiThree b k) x : ℂ)) xi := by
  rw [show (fun y : ℝ ↦ aux_mainBumpTwo_psi b k y) =
      fun y ↦ (C_absDerivFourierTPhiThreeLe 2)⁻¹ *
        windowBasedBumpFunctions.phiThree b k y by
        funext y
        exact aux_mainBumpTwo_psi_apply b k y,
    aux_mainBumpOne_T_const_mul _ _ (aux_mainBumpTwo_phiThree_smooth b k),
    aux_mainAuxOne_fourier_real_const_mul]
end Auto
