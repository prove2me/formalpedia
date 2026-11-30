-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_fourier_complex_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:29:39.954375+00:00
-- url     : https://prove2.me/submissions/13fa9894-bd76-4f1b-ba78-d5fbeb95426c

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (c : ℂ) (f : ℝ → ℂ) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => c * f x) xi =
      c * FourierTransform.fourier f xi := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring
end Auto
