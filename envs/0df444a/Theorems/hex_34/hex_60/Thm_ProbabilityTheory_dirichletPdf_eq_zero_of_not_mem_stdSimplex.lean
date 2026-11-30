-- Prove2me | Theorems.hex_34.hex_60.Thm_ProbabilityTheory_dirichletPdf_eq_zero_of_not_mem_stdSimplex
-- name    : ProbabilityTheory.dirichletPdf_eq_zero_of_not_mem_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:20:16.019319+00:00
-- url     : https://prove2.me/theorems/346038af-d2d2-5457-996c-03381b19be6e
-- title:
--   Probability Theory: dirichlet Pdf eq zero of not mem std Simplex
-- statement:
--   The Dirichlet density vanishes outside `Convexity.StdSimplex.coordinateSet ℝ ι`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L185-L188
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L185-L188

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.dirichletPdf_eq_zero_of_not_mem_stdSimplex
    (b : ι → ℝ) {u : ι → ℝ} (hu : u ∉ Convexity.StdSimplex.coordinateSet ℝ ι) :
    dirichletPdf b u = 0 := by sorry
