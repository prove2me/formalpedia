-- Prove2me | Theorems.hex_22.hex_08.Thm_DirichletTransform_IsRegCarlsonSContinuation_analyticOnNhd
-- name    : DirichletTransform.IsRegCarlsonSContinuation.analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:27.840061+00:00
-- url     : https://prove2.me/theorems/2208ceb7-2b4d-40f7-afe8-13907f02ecbd
-- title:
--   Is Reg Carlson SContinuation: analytic On Nhd
-- statement:
--   A regularized Carlson `S` continuation is entire in the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L26-L28
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L26-L28

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_17.hex_50.Thm_DirichletTransform_IsRegCarlsonContinuation_analyticOnNhd

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonSContinuation.analyticOnNhd {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonSContinuation z G) : AnalyticOnNhd ℂ G Set.univ := by sorry
