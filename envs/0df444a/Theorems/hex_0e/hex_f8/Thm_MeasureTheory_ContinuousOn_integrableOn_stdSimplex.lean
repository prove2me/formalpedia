-- Prove2me | Theorems.hex_0e.hex_f8.Thm_MeasureTheory_ContinuousOn_integrableOn_stdSimplex
-- name    : MeasureTheory.ContinuousOn.integrableOn_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:30:54.486779+00:00
-- url     : https://prove2.me/theorems/0ef86092-78e1-5561-864d-7549b5417ad5
-- title:
--   Continuous On: integrable On std Simplex
-- statement:
--   Continuous functions are integrable on the standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L97-L108
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L97-L108

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical

theorem MeasureTheory.ContinuousOn.integrableOn_stdSimplex
    [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E]
    {f : (ι → ℝ) → E}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    IntegrableOn f (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by sorry
