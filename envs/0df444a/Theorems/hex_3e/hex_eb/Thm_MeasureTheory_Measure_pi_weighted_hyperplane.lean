-- Prove2me | Theorems.hex_3e.hex_eb.Thm_MeasureTheory_Measure_pi_weighted_hyperplane
-- name    : MeasureTheory.Measure.pi_weighted_hyperplane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:23.530642+00:00
-- url     : https://prove2.me/theorems/3eebc2fc-8b3a-5edf-9ff0-4e4fe3b6a574
-- title:
--   Measure: pi weighted hyperplane
-- statement:
--   A level set of a weighted coordinate sum has product measure zero if one of its
--   coefficients is nonzero. This is the finite-product form of the fact that a proper affine
--   hyperplane is Lebesgue-null; compare `pi_hyperplane` and `addHaar_affineSubspace`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L103-L128
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L103-L128

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure

theorem MeasureTheory.Measure.pi_weighted_hyperplane {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (a : ι → ℝ) (i : ι)
    [NullSingletonClass (μ i)] (hi : a i ≠ 0) (c : ℝ) :
    Measure.pi μ {x | ∑ j, a j * x j = c} = 0 := by sorry
