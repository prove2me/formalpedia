-- Prove2me | Theorems.hex_42.hex_3e.Thm_DirichletTransform_TwoVariable_equalLContinued_eq_integral
-- name    : DirichletTransform.TwoVariable.equalLContinued_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:05:49.57604+00:00
-- url     : https://prove2.me/theorems/423ea3db-3f33-5b6c-8b20-939b55112932
-- title:
--   Two Variable: equal LContinued eq integral
-- statement:
--   Agreement of ordinary equal-parameter L with its convergent integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L117-L122
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L117-L122

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.equalLContinued_eq_integral (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (hβ : 0 < β.re) :
    equalLContinued t x y hz β = carlsonLIntegral t (pair β β) (pair x y) := by sorry
