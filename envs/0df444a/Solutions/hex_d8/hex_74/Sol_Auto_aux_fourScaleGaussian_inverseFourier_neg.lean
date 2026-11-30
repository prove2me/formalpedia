-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_inverseFourier_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:10:23.300289+00:00
-- url     : https://prove2.me/submissions/45ef1108-cf06-4e0e-a5d2-5380cf08361d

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
theorem _root_.solution (f : ℝ → ℂ) :
    FourierTransformInv.fourierInv (fun xi : ℝ => -f xi) =
      fun x : ℝ => -FourierTransformInv.fourierInv f x := by
  funext x
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp_rw [smul_neg]
  exact integral_neg _
end Auto
