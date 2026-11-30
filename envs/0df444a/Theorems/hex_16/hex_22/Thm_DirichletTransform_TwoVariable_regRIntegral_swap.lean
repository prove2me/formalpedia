-- Prove2me | Theorems.hex_16.hex_22.Thm_DirichletTransform_TwoVariable_regRIntegral_swap
-- name    : DirichletTransform.TwoVariable.regRIntegral_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:54.974768+00:00
-- url     : https://prove2.me/theorems/16229163-40fe-4738-85e5-2d011a8d9de4
-- title:
--   Two Variable: reg RIntegral swap
-- statement:
--   Simultaneously exchanging the two parameters and variables leaves the native
--   regularized two-variable R-integral unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L24-L32
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L24-L32

module
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regRIntegral_swap (t b₀ b₁ z₀ z₁ : ℂ) :
    regRIntegral t b₁ b₀ z₁ z₀ = regRIntegral t b₀ b₁ z₀ z₁ := by sorry
