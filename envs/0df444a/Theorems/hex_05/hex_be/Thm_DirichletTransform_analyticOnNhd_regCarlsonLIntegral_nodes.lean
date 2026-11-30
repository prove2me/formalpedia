-- Prove2me | Theorems.hex_05.hex_be.Thm_DirichletTransform_analyticOnNhd_regCarlsonLIntegral_nodes
-- name    : DirichletTransform.analyticOnNhd_regCarlsonLIntegral_nodes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:03:04.068003+00:00
-- url     : https://prove2.me/theorems/05bea473-6d18-593c-8b89-371bd8a2482c
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson LIntegral nodes
-- statement:
--   On the native convergence region, L is holomorphic jointly in all nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L61-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L61-L67

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonLIntegral_nodes (t : ℂ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (regCarlsonLIntegral t b) carlsonRVariableDomain := by sorry
