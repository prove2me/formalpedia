-- Prove2me | Theorems.hex_47.hex_2d.Thm_DirichletTransform_integrable_dirichletChartDensity_mul
-- name    : DirichletTransform.integrable_dirichletChartDensity_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:36:14.103667+00:00
-- url     : https://prove2.me/theorems/472d0334-6ac9-5a30-b684-c6c1bca7f1b5
-- title:
--   Dirichlet Transform: integrable dirichlet Chart Density mul
-- statement:
--   The Dirichlet Transform construction uses the integrable dirichlet Chart Density mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L91-L101
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L91-L101

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.integrable_dirichletChartDensity_mul (i : ι) (b : ι → ℂ)
    (hb : b ∈ mvBetaConvergent) {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    Integrable (fun x => dirichletChartDensity i b x * f (stdSimplexCoordMap i x)) := by sorry
