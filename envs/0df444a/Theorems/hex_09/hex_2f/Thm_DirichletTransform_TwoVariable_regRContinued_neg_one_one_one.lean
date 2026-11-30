-- Prove2me | Theorems.hex_09.hex_2f.Thm_DirichletTransform_TwoVariable_regRContinued_neg_one_one_one
-- name    : DirichletTransform.TwoVariable.regRContinued_neg_one_one_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:12:23.194992+00:00
-- url     : https://prove2.me/theorems/092f94aa-b5f8-5356-9ed4-2c19820d0a04
-- title:
--   Two Variable: reg RContinued neg one one one
-- statement:
--   Carlson's logarithmic elementary function, for distinct nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L102-L107
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L102-L107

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

theorem DirichletTransform.TwoVariable.regRContinued_neg_one_one_one (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (hxy : x ≠ y) :
    regCarlsonRContinued (-1) (pair x y) hz (pair 1 1) =
      (log y - log x) / (y - x) := by sorry
