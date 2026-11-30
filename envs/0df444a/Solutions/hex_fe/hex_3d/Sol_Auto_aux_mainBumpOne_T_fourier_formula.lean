-- Prove2me | solution 1 for Auto.aux_mainBumpOne_T_fourier_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:58.172709+00:00
-- url     : https://prove2.me/submissions/ec07e560-43ef-40e4-9b8c-9843910d09c1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_48.hex_ff.Thm_Auto_aux_mainBumpOne_T_cast_eq
public import Theorems.hex_af.hex_5f.Thm_Auto_fourierDerivativeMul


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (m : ℕ) (xi : ℝ) :
    iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ))) xi =
      - ((m : ℂ) * iteratedDeriv m
            (FourierTransform.fourier (fun x : ℝ ↦ (phi x : ℂ))) xi +
          (xi : ℂ) * iteratedDeriv (m + 1)
            (FourierTransform.fourier (fun x : ℝ ↦ (phi x : ℂ))) xi) := by
  let phiC : SchwartzMap ℝ ℂ :=
    phi.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hphiC : (phiC : ℝ → ℂ) = fun x : ℝ => (phi x : ℂ) := by
    funext x
    simp [phiC, SchwartzMap.postcompCLM_apply]
  have hsmooth : ContDiff ℝ 1 (fun x : ℝ => phi x) := by
    exact phi.smooth 1
  rw [aux_mainBumpOne_T_cast_eq _ hsmooth, ← hphiC]
  simpa using Auto.fourierDerivativeMul phiC m xi
end Auto
