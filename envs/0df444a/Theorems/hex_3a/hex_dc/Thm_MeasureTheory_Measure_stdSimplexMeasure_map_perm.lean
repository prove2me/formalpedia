-- Prove2me | Theorems.hex_3a.hex_dc.Thm_MeasureTheory_Measure_stdSimplexMeasure_map_perm
-- name    : MeasureTheory.Measure.stdSimplexMeasure_map_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:43:34.161098+00:00
-- url     : https://prove2.me/theorems/3adccb32-c596-571a-a3b8-1865802c7d1c
-- title:
--   Measure: std Simplex Measure map perm
-- statement:
--   The pushforward of `stdSimplexMeasure` under a coordinate permutation is
--   `stdSimplexMeasure` itself — the `Measure.map` equation extracted from
--   `measurePreserving_stdSimplexMeasure_perm`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L309-L311
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L309-L311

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

theorem MeasureTheory.Measure.stdSimplexMeasure_map_perm (σ : Equiv.Perm ι) :
  Measure.map (fun x ↦ x ∘ σ) stdSimplexMeasure = stdSimplexMeasure := by sorry
