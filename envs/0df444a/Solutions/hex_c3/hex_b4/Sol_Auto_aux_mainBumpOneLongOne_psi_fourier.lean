-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_psi_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:28.526812+00:00
-- url     : https://prove2.me/submissions/5020f12d-898e-4edd-94a1-a4aadb9ddcda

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
public import Theorems.hex_5c.hex_85.Thm_Auto_aux_mainBumpOneLongOne_fourier_sub_of_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ => (aux_mainBumpOneLongOne_psi phi0 phi1 x : ℂ)) xi =
      (((2 * C_uniPair)⁻¹ : ℝ) : ℂ) *
        (FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ)) xi -
          FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ)) xi) := by
  rw [show (fun x : ℝ => (aux_mainBumpOneLongOne_psi phi0 phi1 x : ℂ)) =
      fun x => (((2 * C_uniPair)⁻¹ * (phi0 x - phi1 x) : ℝ) : ℂ) by
        funext x
        simp [aux_mainBumpOneLongOne_psi, smul_apply]
    ]
  rw [aux_mainAuxOne_fourier_real_const_mul,
    aux_mainBumpOneLongOne_fourier_sub_of_integrable _ _ phi0.integrable phi1.integrable]
end Auto
