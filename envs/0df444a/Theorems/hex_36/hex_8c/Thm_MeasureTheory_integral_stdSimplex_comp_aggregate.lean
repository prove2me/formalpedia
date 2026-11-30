-- Prove2me | Theorems.hex_36.hex_8c.Thm_MeasureTheory_integral_stdSimplex_comp_aggregate
-- name    : MeasureTheory.integral_stdSimplex_comp_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:52:37.097434+00:00
-- url     : https://prove2.me/theorems/368c1d8a-8566-46c0-8b6e-8a332abc574d
-- title:
--   Measure Theory: integral std Simplex comp aggregate
-- statement:
--   Transformation of integrals under coordinate aggregation. The measurability hypothesis is
--   stated for the weighted target measure, which is exactly the push-forward measure occurring in
--   the change of variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Aggregation.lean#L40-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Aggregation.lean#L40-L104

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_71.hex_12.Def_StdSimplexMeasure_Integral_Aggregation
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

theorem MeasureTheory.integral_stdSimplex_comp_aggregate
    {κ : Type*} [Fintype κ]
    (f : ι → κ) (hf : Function.Surjective f)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (κ → ℝ) → E)
    (hg : AEStronglyMeasurable g
      (((stdSimplexMeasure (ι := κ)).restrict (Convexity.StdSimplex.coordinateSet ℝ κ)).withDensity
        (stdSimplexAggregateDensity f))) :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι,
        g (stdSimplexAggregate f u) ∂stdSimplexMeasure
      =
    ∫ v in Convexity.StdSimplex.coordinateSet ℝ κ,
        (∏ k,
          v k ^ (stdSimplexAggregateFiberCard f k - 1) /
            Nat.factorial
              (stdSimplexAggregateFiberCard f k - 1)) •
          g v
        ∂stdSimplexMeasure := by sorry
