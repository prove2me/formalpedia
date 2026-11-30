-- Prove2me | Theorems.hex_16.hex_2d.Thm_MeasureTheory_integral_stdSimplex_comp_perm
-- name    : MeasureTheory.integral_stdSimplex_comp_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:30:40.94654+00:00
-- url     : https://prove2.me/theorems/162dfc05-acbe-5c42-a4a9-281b5dbb954f
-- title:
--   Measure Theory: integral std Simplex comp perm
-- statement:
--   The integral of a function over the standard simplex is invariant under coordinate
--   permutations.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L80-L94
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L80-L94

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

theorem MeasureTheory.integral_stdSimplex_comp_perm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm ι) (f : (ι → ℝ) → E) :
  ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, f (u ∘ σ) ∂stdSimplexMeasure =
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, f u ∂stdSimplexMeasure := by sorry
