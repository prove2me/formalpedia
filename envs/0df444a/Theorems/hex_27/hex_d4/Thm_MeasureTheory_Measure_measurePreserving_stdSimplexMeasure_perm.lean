-- Prove2me | Theorems.hex_27.hex_d4.Thm_MeasureTheory_Measure_measurePreserving_stdSimplexMeasure_perm
-- name    : MeasureTheory.Measure.measurePreserving_stdSimplexMeasure_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:44:20.381991+00:00
-- url     : https://prove2.me/theorems/27d409a4-54a6-4580-9c3a-aad956eb1302
-- title:
--   Measure: measure Preserving std Simplex Measure perm
-- statement:
--   Permuting coordinates is a measure-preserving transformation of `stdSimplexMeasure`:
--   the map `x ↦ x ∘ σ` is measurable, and it pushes `stdSimplexMeasure` forward to itself.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L294-L304
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L294-L304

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

theorem MeasureTheory.Measure.measurePreserving_stdSimplexMeasure_perm (σ : Equiv.Perm ι) :
  MeasurePreserving (fun x => x ∘ σ)
    stdSimplexMeasure stdSimplexMeasure := by sorry
