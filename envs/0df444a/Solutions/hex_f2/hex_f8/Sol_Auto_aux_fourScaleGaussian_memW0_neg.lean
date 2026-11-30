-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_memW0_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:06:15.519483+00:00
-- url     : https://prove2.me/submissions/94efe867-3ab0-40a5-85ba-7b3b263fe0f8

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
theorem _root_.solution (f : ℝ → ℂ) (hf : MemW0 f) :
    MemW0 (fun x => -f x) := by
  refine ⟨hf.1.neg, ?_⟩
  have hEnvelope : wienerEnvelope (fun x : ℝ => -f x) 1 = wienerEnvelope f 1 := by
    funext x
    simp [wienerEnvelope]
  rw [hEnvelope]
  exact hf.2
end Auto
