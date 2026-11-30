-- Prove2me | Theorems.hex_09.hex_fa.Thm_MeasureTheory_Measure_ae_weighted_hyperplane
-- name    : MeasureTheory.Measure.ae_weighted_hyperplane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:01.208172+00:00
-- url     : https://prove2.me/theorems/09fa9dfb-b64d-531f-80ac-86df0a34ecf2
-- title:
--   Measure: ae weighted hyperplane
-- statement:
--   Almost every point of a finite real product lies off a nontrivial weighted hyperplane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L131-L135
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L131-L135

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

theorem MeasureTheory.Measure.ae_weighted_hyperplane {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (a : ι → ℝ) (i : ι)
    [NullSingletonClass (μ i)] (hi : a i ≠ 0) (c : ℝ) :
    ∀ᵐ x ∂Measure.pi μ, ∑ j, a j * x j ≠ c := by sorry
