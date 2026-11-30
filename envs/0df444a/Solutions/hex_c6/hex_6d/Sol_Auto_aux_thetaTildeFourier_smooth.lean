-- Prove2me | solution 1 for Auto.aux_thetaTildeFourier_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:45.612193+00:00
-- url     : https://prove2.me/submissions/797a010e-9c70-4318-8270-874274eee3ec

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_10.hex_10.Thm_Auto_thetaTildeSchwartz_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    ContDiff ℝ 3 (aux_thetaTildeFourier b) := by
  let Phi : SchwartzMap ℝ ℂ :=
    (thetaTildeSchwartz b).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hPhi : (Phi : ℝ → ℂ) = fun x : ℝ =>
      (windowBasedBumpFunctions.thetaTilde b x : ℂ) := by
    funext x
    simp [Phi, thetaTildeSchwartz_apply,
      SchwartzMap.postcompCLM_apply]
  have hs : ContDiff ℝ 3 (FourierTransform.fourier Phi : ℝ → ℂ) :=
    (FourierTransform.fourier Phi).smooth 3
  rw [SchwartzMap.fourier_coe, hPhi] at hs
  exact hs
end Auto
