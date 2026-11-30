-- Prove2me | Theorems.hex_1d.hex_de.Thm_ProbabilityTheory_integral_dirichletMeasure_coordinate_sq
-- name    : ProbabilityTheory.integral_dirichletMeasure_coordinate_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:34.630545+00:00
-- url     : https://prove2.me/theorems/1dde005c-32f8-56a4-985b-381bdea0d422
-- title:
--   Probability Theory: integral dirichlet Measure coordinate sq
-- statement:
--   The second raw moment of one coordinate under a Dirichlet measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L168-L192
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L168-L192

module
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.integral_dirichletMeasure_coordinate_sq
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (i : ι) :
    ∫ u, (u i) ^ 2 ∂(dirichletMeasure b) =
      b i * (b i + 1) / ((∑ j, b j) * (∑ j, b j + 1)) := by sorry
