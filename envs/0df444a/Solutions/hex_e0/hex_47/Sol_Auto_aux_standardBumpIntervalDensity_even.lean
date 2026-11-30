-- Prove2me | solution 1 for Auto.aux_standardBumpIntervalDensity_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:43.31571+00:00
-- url     : https://prove2.me/submissions/452d4990-c286-410d-a05f-22e0a230073e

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
theorem _root_.solution (r x : ℝ) :
    aux_standardBumpIntervalDensity r (-x) = aux_standardBumpIntervalDensity r x := by
  have hmem : -x ∈ Set.Icc (-r) r ↔ x ∈ Set.Icc (-r) r := by
    constructor <;> rintro ⟨hx1, hx2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Set.Icc (-r) r <;>
    simp [aux_standardBumpIntervalDensity, hx, hmem]
end Auto
