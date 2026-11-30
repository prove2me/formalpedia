-- Prove2me | Theorems.hex_0f.hex_80.Thm_DirichletTransform_exists_regDirichletContinuation_of_unique
-- name    : DirichletTransform.exists_regDirichletContinuation_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:08:07.234795+00:00
-- url     : https://prove2.me/theorems/0f80fe63-d370-5779-8bd8-e913ae9240a7
-- title:
--   Dirichlet Transform: exists reg Dirichlet Continuation of unique
-- statement:
--   On a singleton index type the regularized Dirichlet integral is `f 1 / Gamma b`, hence
--   entire in the Dirichlet parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L94-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L94-L118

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

theorem DirichletTransform.exists_regDirichletContinuation_of_unique [Unique ι]
    {f : (ι → ℝ) → ℂ} (_hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    ∃ F : (ι → ℂ) → ℂ,
      AnalyticOn ℂ F Set.univ ∧
        Set.EqOn F (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by sorry
