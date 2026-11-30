-- Prove2me | Theorems.hex_11.hex_6b.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex_toReal
-- name    : MeasureTheory.Measure.stdSimplexMeasure_stdSimplex_toReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:44:18.351072+00:00
-- url     : https://prove2.me/theorems/116bbe42-d347-43ce-b47e-24b2766169ca
-- title:
--   Measure: std Simplex Measure std Simplex to Real
-- statement:
--   Real-valued form of the coordinate-volume formula for the standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L328-L332
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L328-L332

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

theorem MeasureTheory.Measure.stdSimplexMeasure_stdSimplex_toReal [Nonempty ι] :
  (stdSimplexMeasure (Convexity.StdSimplex.coordinateSet ℝ ι)).toReal =
    1 / (Nat.factorial (Fintype.card ι - 1) : ℝ) := by sorry
