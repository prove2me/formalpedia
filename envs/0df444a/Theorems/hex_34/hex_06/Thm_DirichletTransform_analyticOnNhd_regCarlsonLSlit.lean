-- Prove2me | Theorems.hex_34.hex_06.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit
-- name    : DirichletTransform.analyticOnNhd_regCarlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:58:22.837376+00:00
-- url     : https://prove2.me/theorems/3406d98c-ea6c-5ff8-8fa3-343db9d5cd43
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson LSlit
-- statement:
--   The Dirichlet Transform construction uses the analytic On Nhd reg Carlson LSlit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L76-L78
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L76-L78

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonLSlit (t : ℂ) (b : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonLSlit t b) carlsonRSlitDomain := by sorry
