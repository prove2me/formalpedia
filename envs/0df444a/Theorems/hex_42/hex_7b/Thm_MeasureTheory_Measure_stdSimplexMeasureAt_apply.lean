-- Prove2me | Theorems.hex_42.hex_7b.Thm_MeasureTheory_Measure_stdSimplexMeasureAt_apply
-- name    : MeasureTheory.Measure.stdSimplexMeasureAt_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:44:20.934057+00:00
-- url     : https://prove2.me/theorems/427b4d4a-fca7-4d0a-9497-d2e589c7dc1e
-- title:
--   Measure: std Simplex Measure At apply
-- statement:
--   The projected measure of a measurable set: `stdSimplexMeasureAt i s` equals the volume
--   of the preimage of `s` under `stdSimplexCoordMap i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L342-L347
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L342-L347

module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem MeasureTheory.Measure.stdSimplexMeasureAt_apply
    (i : ι) {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    stdSimplexMeasureAt i s =
      volume (stdSimplexCoordMap i ⁻¹' s) := by sorry
