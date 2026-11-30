-- Prove2me | Theorems.hex_3a.hex_c6.Thm_DirichletTransform_analyticOnNhd_regCarlsonDirichletAverage_nodes
-- name    : DirichletTransform.analyticOnNhd_regCarlsonDirichletAverage_nodes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:00.229338+00:00
-- url     : https://prove2.me/theorems/3ac66caa-3b3d-4d94-8123-0fbaba563067
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson Dirichlet Average nodes
-- statement:
--   **Carlson 5.3-3, node-variable part.** On a convex domain of holomorphy, a regularized
--   Carlson average is analytic in all node variables throughout the corresponding product domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Analytic.lean#L18-L126
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Analytic.lean#L18-L126

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_2a.hex_54.Def_Dirichlet_Average_Associated_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonDirichletAverage_nodes
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (fun z => regCarlsonDirichletAverage b z f)
      {z : ι → ℂ | Set.range z ⊆ Ω} := by sorry
