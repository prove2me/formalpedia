-- Prove2me | Theorems.hex_07.hex_58.Thm_DirichletTransform_TwoVariable_deriv_regRContinued_exponent_transfer
-- name    : DirichletTransform.TwoVariable.deriv_regRContinued_exponent_transfer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:34:17.79413+00:00
-- url     : https://prove2.me/theorems/0758905a-dfcc-5549-b3ab-97a0e0be489a
-- title:
--   Two Variable: deriv reg RContinued exponent transfer
-- statement:
--   Chain rule for the exponent and a sum-preserving parameter transfer.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L212-L238
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L212-L238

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

theorem DirichletTransform.TwoVariable.deriv_regRContinued_exponent_transfer (t u v x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    deriv (fun s => regCarlsonRContinued s (pair x y) hz (pair (u + s) (v - s))) t =
      regCarlsonLContinued t (pair x y) hz (pair (u + t) (v - t)) +
        regRParameterTransfer t (u + t) (v - t) x y hz := by sorry
