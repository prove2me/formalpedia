-- Prove2me | Theorems.hex_1a.hex_16.Thm_MeasureTheory_Measure_volume_setOf_fin_sum_eq
-- name    : MeasureTheory.Measure.volume_setOf_fin_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:19.099767+00:00
-- url     : https://prove2.me/theorems/1a166487-f5fe-4f76-b030-c642c8608a8e
-- title:
--   Measure: volume set Of fin sum eq
-- statement:
--   A level set of the coordinate sum in a nonempty finite real product has volume zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L163-L166
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L163-L166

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

theorem MeasureTheory.Measure.volume_setOf_fin_sum_eq {n : ℕ} (hn : 0 < n) (c : ℝ) :
    volume {x : Fin n → ℝ | ∑ i, x i = c} = 0 := by sorry
