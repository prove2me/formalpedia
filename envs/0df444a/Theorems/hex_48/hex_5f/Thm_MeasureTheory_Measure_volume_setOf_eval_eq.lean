-- Prove2me | Theorems.hex_48.hex_5f.Thm_MeasureTheory_Measure_volume_setOf_eval_eq
-- name    : MeasureTheory.Measure.volume_setOf_eval_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:11.198049+00:00
-- url     : https://prove2.me/theorems/485fbf06-3323-475e-b660-ca84aa478555
-- title:
--   Measure: volume set Of eval eq
-- statement:
--   A level set of a coordinate projection in a finite real product has volume zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L146-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L146-L149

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

theorem MeasureTheory.Measure.volume_setOf_eval_eq {ι : Type*} [Fintype ι] (i : ι) (c : ℝ) :
    volume {x : ι → ℝ | x i = c} = 0 := by sorry
