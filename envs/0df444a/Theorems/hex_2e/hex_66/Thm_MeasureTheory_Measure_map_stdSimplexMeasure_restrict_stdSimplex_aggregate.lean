-- Prove2me | Theorems.hex_2e.hex_66.Thm_MeasureTheory_Measure_map_stdSimplexMeasure_restrict_stdSimplex_aggregate
-- name    : MeasureTheory.Measure.map_stdSimplexMeasure_restrict_stdSimplex_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:52:15.293079+00:00
-- url     : https://prove2.me/theorems/2e66c50c-96aa-5668-a296-6e5e26fabce9
-- title:
--   Measure: map std Simplex Measure restrict std Simplex aggregate
-- statement:
--   Pushing the restricted simplex measure forward under coordinate aggregation gives the
--   restricted target simplex measure weighted by the product of the fiber-volume densities.
--
--   This is the standard-simplex form of `lintegral_posSimplex_comp_aggregate`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Aggregation.lean#L254-L393
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Aggregation.lean#L254-L393

module
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
public import Definitions.hex_47.hex_b5.Def_StdSimplexMeasure_Measure_Aggregation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem MeasureTheory.Measure.map_stdSimplexMeasure_restrict_stdSimplex_aggregate
    {κ : Type*} [Fintype κ]
    (f : ι → κ) (hf : Function.Surjective f) :
    Measure.map (stdSimplexAggregate f)
      ((stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι))
      =
    ((stdSimplexMeasure (ι := κ)).restrict (Convexity.StdSimplex.coordinateSet ℝ κ)).withDensity
      (stdSimplexAggregateDensity f) := by sorry
