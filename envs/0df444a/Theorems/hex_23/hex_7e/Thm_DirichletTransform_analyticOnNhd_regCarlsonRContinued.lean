-- Prove2me | Theorems.hex_23.hex_7e.Thm_DirichletTransform_analyticOnNhd_regCarlsonRContinued
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:47.868462+00:00
-- url     : https://prove2.me/theorems/237ee68c-79cb-51c0-aa70-c8e7fcfd9478
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RContinued
-- statement:
--   The continued regularized R-function is entire in all Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L92-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L92-L95

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonRContinued (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (regCarlsonRContinued t z hz) Set.univ := by sorry
