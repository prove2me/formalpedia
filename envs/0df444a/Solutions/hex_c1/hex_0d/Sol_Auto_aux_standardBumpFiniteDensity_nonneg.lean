-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:57:45.63195+00:00
-- url     : https://prove2.me/submissions/0ac8100a-16c4-4882-b82e-ec564f9b56c0

import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic

set_option autoImplicit true
section
section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
theorem _root_.solution (n : ℕ) (x : ℝ) :
    0 ≤ aux_standardBumpFiniteDensity n x  := by
  induction n generalizing x with
  | zero => exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  | succ n ih =>
    simp only [aux_standardBumpFiniteDensity, MeasureTheory.convolution_def]
    refine integral_nonneg (fun t => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    refine mul_nonneg (ih t) ?_
    unfold aux_standardBumpIntervalDensity
    have : 0 < aux_standardBumpRadius n := by unfold aux_standardBumpRadius; positivity
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)


