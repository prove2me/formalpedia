-- Prove2me | solution 1 for Auto.aux_standardBumpIntervalDensity_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:39.235825+00:00
-- url     : https://prove2.me/submissions/901439f3-aceb-484a-959c-893292048283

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
theorem _root_.solution (r : ℝ) :
    Function.support (aux_standardBumpIntervalDensity r) ⊆ Set.Icc (-r) r := by
  intro t ht
  by_contra htr
  change aux_standardBumpIntervalDensity r t ≠ 0 at ht
  simp only [aux_standardBumpIntervalDensity, Set.indicator_apply, if_neg htr, mul_zero] at ht
  exact ht rfl
end Auto
