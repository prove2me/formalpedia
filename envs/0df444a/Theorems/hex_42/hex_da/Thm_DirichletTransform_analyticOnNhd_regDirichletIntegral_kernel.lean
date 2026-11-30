-- Prove2me | Theorems.hex_42.hex_da.Thm_DirichletTransform_analyticOnNhd_regDirichletIntegral_kernel
-- name    : DirichletTransform.analyticOnNhd_regDirichletIntegral_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:39.524056+00:00
-- url     : https://prove2.me/theorems/42da6c00-6393-57b4-b1bd-13c115797ca7
-- title:
--   Dirichlet Transform: analytic On Nhd reg Dirichlet Integral kernel
-- statement:
--   A native Dirichlet integral preserves holomorphic dependence on auxiliary parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L34-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L34-L83

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticOnNhd_regDirichletIntegral_kernel
    {U : Set (κ → ℂ)} (hU : IsOpen U) {W : Set ((κ → ℂ) × (ι → ℂ))}
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (fun z => regDirichletIntegral b (fun u => H (z, fun i => (u i : ℂ)))) U := by sorry
