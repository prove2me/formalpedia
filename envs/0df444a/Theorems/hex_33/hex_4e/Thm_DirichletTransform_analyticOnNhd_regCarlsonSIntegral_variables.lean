-- Prove2me | Theorems.hex_33.hex_4e.Thm_DirichletTransform_analyticOnNhd_regCarlsonSIntegral_variables
-- name    : DirichletTransform.analyticOnNhd_regCarlsonSIntegral_variables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:25.734083+00:00
-- url     : https://prove2.me/theorems/334e6d41-2657-5de4-bc3d-6bdea8a594e0
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson SIntegral variables
-- statement:
--   On the native Dirichlet convergence region, the regularized integral is jointly entire
--   in the Carlson variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L122-L129
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L122-L129

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonSIntegral_variables {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (regCarlsonSIntegral b) Set.univ := by sorry
