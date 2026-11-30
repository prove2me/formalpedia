-- Prove2me | Theorems.hex_23.hex_8c.Thm_DirichletTransform_TwoVariable_hasDerivAt_equalRContinued_L
-- name    : DirichletTransform.TwoVariable.hasDerivAt_equalRContinued_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:01:53.283135+00:00
-- url     : https://prove2.me/theorems/238c764f-dee3-55d9-ba1e-89bfaa2d2bcd
-- title:
--   Two Variable: has Deriv At equal RContinued L
-- statement:
--   The ordinary equal-parameter L-function is the exponent derivative of ordinary R.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L75-L78
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L75-L78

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

theorem DirichletTransform.TwoVariable.hasDerivAt_equalRContinued_L (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => equalRContinued s x y hz β) (equalLContinued t x y hz β) t := by sorry
