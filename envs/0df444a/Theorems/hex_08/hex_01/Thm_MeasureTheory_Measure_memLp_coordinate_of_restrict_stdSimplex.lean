-- Prove2me | Theorems.hex_08.hex_01.Thm_MeasureTheory_Measure_memLp_coordinate_of_restrict_stdSimplex
-- name    : MeasureTheory.Measure.memLp_coordinate_of_restrict_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:08:37.111046+00:00
-- url     : https://prove2.me/theorems/0801c572-3b33-4a39-83dc-af4279764371
-- title:
--   Measure: mem Lp coordinate of restrict std Simplex
-- statement:
--   Coordinates belong to every `Lᵖ` space for a finite measure supported on the simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L391-L401
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L391-L401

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

theorem MeasureTheory.Measure.memLp_coordinate_of_restrict_stdSimplex
    {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ.restrict (Convexity.StdSimplex.coordinateSet ℝ ι) = μ) (i : ι) (p : ENNReal) :
    MemLp (fun u : ι → ℝ => u i) p μ := by sorry
