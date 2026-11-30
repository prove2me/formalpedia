-- Prove2me | Theorems.hex_33.hex_c5.Thm_MeasureTheory_integral_stdSimplex_explicit_monomial_succ
-- name    : MeasureTheory.integral_stdSimplex_explicit_monomial_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:40:52.99557+00:00
-- url     : https://prove2.me/theorems/33c5dbcb-1a5a-40fb-aa3c-ba8c50ba69d9
-- title:
--   Measure Theory: integral std Simplex explicit monomial succ
-- statement:
--   Reduce a monomial integral on a nontrivial simplex to the monomial integral on the simplex
--   obtained by deleting coordinate `i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Monomial.lean#L39-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Monomial.lean#L39-L118

module
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_d7.hex_9a.Def_StdSimplexMeasure_Integral_Monomial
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

theorem MeasureTheory.integral_stdSimplex_explicit_monomial_succ [Nontrivial ι] (i : ι) (m : ι → ℕ) :
  ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, (∏ j, u j ^ m j) ∂stdSimplexMeasure =
    (Nat.factorial (m i) * Nat.factorial (card ι + (∑ j, m j) - 2 - m i)
      / Nat.factorial (card ι + ∑ j, m j - 1) : ℝ)
      * ∫ u in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i}, (∏ j, u j ^ m j.val) ∂stdSimplexMeasure := by sorry
