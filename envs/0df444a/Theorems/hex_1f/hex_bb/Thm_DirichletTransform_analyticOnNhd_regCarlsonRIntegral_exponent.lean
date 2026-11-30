-- Prove2me | Theorems.hex_1f.hex_bb.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral_exponent
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRIntegral_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:26.239434+00:00
-- url     : https://prove2.me/theorems/1fbb0aa1-e01d-5303-b35a-ccdb7cdf841c
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RIntegral exponent
-- statement:
--   The regularized native R-integral is entire in its exponent.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Exponent.lean#L83-L89
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Exponent.lean#L83-L89

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonRIntegral_exponent {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun t ↦ regCarlsonRIntegral t b z) Set.univ := by sorry
