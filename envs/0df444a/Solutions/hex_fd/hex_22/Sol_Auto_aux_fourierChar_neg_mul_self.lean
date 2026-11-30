-- Prove2me | solution 1 for Auto.aux_fourierChar_neg_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:26.852733+00:00
-- url     : https://prove2.me/submissions/47a531cd-1306-4328-8674-2546fbbd56c8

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
theorem _root_.solution (u : ℝ) :
    (Real.fourierChar (-u) : ℂ) * Real.fourierChar u = 1 := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  rw [← Complex.exp_add]
  simp
end Auto
