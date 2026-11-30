-- Prove2me | solution 1 for Auto.phiFour_T_fourier_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:14.637778+00:00
-- url     : https://prove2.me/submissions/e5cc9386-2cad-434c-b65b-a805ea15f95e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_ef.hex_72.Thm_Auto_phiFour_T_fourier_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ =>
        ((Auto.aux_T
          (fun y : ℝ => windowBasedBumpFunctions.phiFour b k y) x : ℝ) : ℂ)) xi *
      FourierTransform.fourier
        (fun x : ℝ =>
          ((Auto.aux_T
            (fun y : ℝ => windowBasedBumpFunctions.phiFour b k y) x : ℝ) : ℂ)) (-xi) =
      (2 * Real.pi * Complex.I * (xi : ℂ) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi -
        ((2 : ℝ) ^ k : ℂ) * (xi : ℂ) *
          iteratedDeriv 1 (FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi) *
      (2 * Real.pi * Complex.I * ((-xi) : ℂ) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi) -
        ((2 : ℝ) ^ k : ℂ) * ((-xi) : ℂ) *
          iteratedDeriv 1 (FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) (-xi)) := by
  rw [phiFour_T_fourier_eq, phiFour_T_fourier_eq]
  have hnegcast : ((-xi : ℝ) : ℂ) = -(xi : ℂ) := by norm_num
  rw [hnegcast]
  have hphase :
      (Real.fourierChar (-(xi * (2 : ℝ) ^ (-k)))).1 *
        (Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k)))).1 = 1 := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply]
    rw [← Complex.exp_add]
    simp
  let A : ℂ := 2 * Real.pi * Complex.I * (xi : ℂ) *
      FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi -
    ((2 : ℝ) ^ k : ℂ) * (xi : ℂ) *
      iteratedDeriv 1 (FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi
  let B : ℂ := 2 * Real.pi * Complex.I * (-(xi : ℂ)) *
      FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) (-xi) -
    ((2 : ℝ) ^ k : ℂ) * (-(xi : ℂ)) *
      iteratedDeriv 1 (FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) (-xi)
  change (Real.fourierChar (-(xi * (2 : ℝ) ^ (-k)))).1 * A *
      ((Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k)))).1 * B) = A * B
  calc
    (Real.fourierChar (-(xi * (2 : ℝ) ^ (-k)))).1 * A *
        ((Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k)))).1 * B) =
        ((Real.fourierChar (-(xi * (2 : ℝ) ^ (-k)))).1 *
          (Real.fourierChar (-((-xi) * (2 : ℝ) ^ (-k)))).1) * (A * B) := by ring
    _ = A * B := by rw [hphase]; ring
end Auto
