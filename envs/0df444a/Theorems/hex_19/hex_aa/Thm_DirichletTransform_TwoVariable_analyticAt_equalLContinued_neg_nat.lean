-- Prove2me | Theorems.hex_19.hex_aa.Thm_DirichletTransform_TwoVariable_analyticAt_equalLContinued_neg_nat
-- name    : DirichletTransform.TwoVariable.analyticAt_equalLContinued_neg_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:04:00.519704+00:00
-- url     : https://prove2.me/theorems/19aa5a24-b7c8-5d67-899e-19d01e6181ea
-- title:
--   Two Variable: analytic At equal LContinued neg nat
-- statement:
--   In particular, the nonpositive integral equal parameters are regular points,
--   not poles of the ordinary L-continuation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L96-L100
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L96-L100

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

theorem DirichletTransform.TwoVariable.analyticAt_equalLContinued_neg_nat (t x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (n : ℕ) :
    AnalyticAt ℂ (equalLContinued t x y hz) (-(n : ℂ)) := by sorry
