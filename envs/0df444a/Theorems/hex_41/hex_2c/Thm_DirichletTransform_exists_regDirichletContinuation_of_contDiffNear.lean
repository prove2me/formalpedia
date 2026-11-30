-- Prove2me | Theorems.hex_41.hex_2c.Thm_DirichletTransform_exists_regDirichletContinuation_of_contDiffNear
-- name    : DirichletTransform.exists_regDirichletContinuation_of_contDiffNear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:39:26.77312+00:00
-- url     : https://prove2.me/theorems/412c4974-3ec8-5088-9d5b-b1b507173729
-- title:
--   Dirichlet Transform: exists reg Dirichlet Continuation of cont Diff Near
-- statement:
--   If `f` has `(card ι - 1) * N` continuous derivatives near the closed simplex,
--   its regularized Dirichlet integral continues to `-N < re (b i)` for every `i`.
--
--   The dimension factor is essential: the former statement with only `N` derivatives was
--   false at intersecting faces. The proof uses `N` tangential integrations by parts in
--   each of the `card ι - 1` free coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L465-L545
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L465-L545

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_regDirichletContinuation_of_contDiffNear {N : ℕ}
    {f : (ι → ℝ) → ℂ} (hf : ContDiffNearStdSimplex ((Fintype.card ι - 1) * N) f) :
    ∃ F : (ι → ℂ) → ℂ,
      AnalyticOn ℂ F (dirichletConvergenceRegion N) ∧
        Set.EqOn F (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by sorry
