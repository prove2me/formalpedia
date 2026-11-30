-- Prove2me | Theorems.hex_2e.hex_f4.Thm_ProbabilityTheory_continuous_stdSimplexAggregate
-- name    : ProbabilityTheory.continuous_stdSimplexAggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:10:52.698875+00:00
-- url     : https://prove2.me/theorems/2ef4f2ad-f5a8-5ce3-a569-ecb807d7d4f6
-- title:
--   Probability Theory: continuous std Simplex Aggregate
-- statement:
--   Coordinate aggregation is continuous, as a linear map on a finite product.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L41-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L41-L43

module
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Theorems.hex_0f.hex_9d.Thm_continuous_stdSimplexAggregate

set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.continuous_stdSimplexAggregate {κ : Type*} [Fintype κ] (f : ι → κ) :
    Continuous (stdSimplexAggregate (R := ℝ) f) := by sorry
