-- Prove2me | Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral
-- name    : DirichletTransform.regCarlsonRContinued_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:52.680787+00:00
-- url     : https://prove2.me/theorems/0a6b0e92-fe52-5dfc-b570-8b5474799fc3
-- title:
--   Dirichlet Transform: reg Carlson RContinued eq integral
-- statement:
--   On the convergence region, the continued function is the native regularized integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L98-L101
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L98-L101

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

theorem DirichletTransform.regCarlsonRContinued_eq_integral (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    regCarlsonRContinued t z hz b = regCarlsonRIntegral t b z := by sorry
