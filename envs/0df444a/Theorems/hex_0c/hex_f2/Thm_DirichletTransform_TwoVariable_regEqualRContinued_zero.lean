-- Prove2me | Theorems.hex_0c.hex_f2.Thm_DirichletTransform_TwoVariable_regEqualRContinued_zero
-- name    : DirichletTransform.TwoVariable.regEqualRContinued_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:44:34.341758+00:00
-- url     : https://prove2.me/theorems/0cf201a8-bac0-50bd-9641-c37c0b1d1221
-- title:
--   Two Variable: reg Equal RContinued zero
-- statement:
--   At exponent zero the entire equal-parameter regularization is reciprocal Gamma.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L236-L246
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L236-L246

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

theorem DirichletTransform.TwoVariable.regEqualRContinued_zero (β x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) :
    regEqualRContinued 0 x y hz β = (Gamma (β + 1 / 2))⁻¹ := by sorry
