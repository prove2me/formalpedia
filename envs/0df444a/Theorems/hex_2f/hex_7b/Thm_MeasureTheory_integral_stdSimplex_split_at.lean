-- Prove2me | Theorems.hex_2f.hex_7b.Thm_MeasureTheory_integral_stdSimplex_split_at
-- name    : MeasureTheory.integral_stdSimplex_split_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:54:08.155223+00:00
-- url     : https://prove2.me/theorems/2f7bf307-83d5-49d2-aaef-e6017e541fab
-- title:
--   Measure Theory: integral std Simplex split at
-- statement:
--   Evaluates an integral over the standard simplex by separating out the `i`-th coordinate.
--   This theorem provides the standard Fubini reduction (integration by slices) for the simplex.
--   It expresses the integral of a function `f` over the $(k-1)$-simplex (where $k$ is `card ι`)
--   as an iterated integral:
--   1. An outer 1D integral over the isolated coordinate $t \in [0, 1]$.
--   2. An inner integral over the $(k-2)$-simplex of the remaining coordinates $v$.
--   Because the remaining coordinates are subject to the constraint $\sum v = 1 - t$, they are
--   scaled by $(1 - t)$ to map them back to a standard unit $(k-1)$-simplex.
--   This change of variables introduces a Jacobian determinant factor of $(1 - t)^{k - 2}$.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L573-L616
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L573-L616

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
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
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

theorem MeasureTheory.integral_stdSimplex_split_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) [Nontrivial ι]
    (f : (ι → ℝ) → E)
    (hf : IntegrableOn f (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure) :
  ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, f u ∂stdSimplexMeasure =
    ∫ t in Set.Icc (0 : ℝ) 1,
      ((1 - t) ^ (card ι - 2)) •
      ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j // j ≠ i}, f (stdSimplexCoordMap i (fun j ↦ (1 - t) * v j))
        ∂stdSimplexMeasure := by sorry
