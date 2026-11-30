-- Prove2me | Theorems.hex_17.hex_50.Thm_DirichletTransform_IsRegCarlsonContinuation_analyticOnNhd
-- name    : DirichletTransform.IsRegCarlsonContinuation.analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:35.901036+00:00
-- url     : https://prove2.me/theorems/1750317f-5ac8-5650-b339-ee29d84931a9
-- title:
--   Is Reg Carlson Continuation: analytic On Nhd
-- statement:
--   A regularized Carlson continuation is entire in the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L56-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L56-L59

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.analyticOnNhd {f : ℂ → ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation f z G) :
    AnalyticOnNhd ℂ G Set.univ := by sorry
