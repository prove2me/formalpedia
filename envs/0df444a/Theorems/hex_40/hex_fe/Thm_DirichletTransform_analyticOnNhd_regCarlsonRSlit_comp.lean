-- Prove2me | Theorems.hex_40.hex_fe.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_comp
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:09:48.359943+00:00
-- url     : https://prove2.me/theorems/40fef0b7-19e4-561e-8860-384b29f6ee45
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RSlit comp
-- statement:
--   Analytic substitutions in all arguments of the slit-plane continuation. No restrictions
--   are imposed on the exponent or Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L67-L124
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L67-L124

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticOnNhd_regCarlsonRSlit_comp
    {U : Set (κ → ℂ)} {t : (κ → ℂ) → ℂ} {b z : (κ → ℂ) → ι → ℂ}
    (hU : IsOpen U) (ht : AnalyticOnNhd ℂ t U)
    (hb : AnalyticOnNhd ℂ b U) (hz : AnalyticOnNhd ℂ z U)
    (hslit : ∀ p ∈ U, z p ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p => regCarlsonRSlit (t p) (b p) (z p)) U := by sorry
