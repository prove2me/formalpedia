-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:07.48215+00:00
-- url     : https://prove2.me/submissions/6f831063-c7c0-4a57-83c0-1c0fd9949ae4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_13.hex_59.Thm_Auto_aux_gaussianBumpEstimate_complexInverseGaussian_contDiff

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    ContDiff ℝ n (fun x : ℝ => (((Auto.gaussian x)⁻¹ : ℝ) : ℂ)) := by
  exact (aux_gaussianBumpEstimate_complexInverseGaussian_contDiff n).of_le (by norm_num)
end Auto
