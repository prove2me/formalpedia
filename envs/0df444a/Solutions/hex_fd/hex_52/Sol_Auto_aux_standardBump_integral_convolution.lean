-- Prove2me | solution 1 for Auto.aux_standardBump_integral_convolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:02.064392+00:00
-- url     : https://prove2.me/submissions/9e656f4f-7c03-44d3-bdf2-35a966ab7520

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x : ℝ, (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x =
      (∫ x : ℝ, f x) * (∫ x : ℝ, g x) := by
  convert MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg using 1
  rfl
end Auto
