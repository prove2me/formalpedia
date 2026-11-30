-- Prove2me | Theorems.hex_43.hex_60.Thm_DirichletTransform_TwoVariable_equalRContinued_zero
-- name    : DirichletTransform.TwoVariable.equalRContinued_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:44:56.373031+00:00
-- url     : https://prove2.me/theorems/4360aed2-15bf-53f6-a930-438718c20cd6
-- title:
--   Two Variable: equal RContinued zero
-- statement:
--   Regression check for the removable values: the exponent-zero function is one,
--   including at `β = 0, -1, -2, ...`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L250-L252
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L250-L252

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.equalRContinued_zero (β x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain)
    (hβ : IsCarlsonGammaRegular (β + 1 / 2)) : equalRContinued 0 x y hz β = 1 := by sorry
