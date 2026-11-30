-- Prove2me | Theorems.hex_25.hex_54.Thm_DirichletTransform_exists_joint_regDirichletContinuation_kernel
-- name    : DirichletTransform.exists_joint_regDirichletContinuation_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:17:36.574734+00:00
-- url     : https://prove2.me/theorems/2554fc0c-9f99-58ef-b0ea-e96cc698672d
-- title:
--   Dirichlet Transform: exists joint reg Dirichlet Continuation kernel
-- statement:
--   Finite-order continuation, jointly in Dirichlet and auxiliary parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L164-L264
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L164-L264

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.exists_joint_regDirichletContinuation_kernel
    (N : ℕ) {U : Set (κ → ℂ)} (hU : IsOpen U)
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    ∃ F : ((ι → ℂ) × (κ → ℂ)) → ℂ,
      AnalyticOnNhd ℂ F (dirichletConvergenceRegion N ×ˢ U) ∧
      ∀ z ∈ U, Set.EqOn (fun b => F (b, z))
        (fun b => regDirichletIntegral b (fun u => H (z, fun i => (u i : ℂ)))) mvBetaConvergent := by sorry
