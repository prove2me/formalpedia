-- Prove2me | Theorems.hex_14.hex_44.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_eq
-- name    : DirichletTransform.TwoVariable.regCarlsonLSlit_pair_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:06:19.262909+00:00
-- url     : https://prove2.me/theorems/14448c22-00d1-5b4c-90d5-fc00d3f46276
-- title:
--   Two Variable: reg Carlson LSlit pair eq
-- statement:
--   Slit-interface compatibility on the node domain of the equal-parameter family.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L137-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L137-L142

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

theorem DirichletTransform.TwoVariable.regCarlsonLSlit_pair_eq (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regCarlsonLSlit t (pair β β) (pair x y) =
      quadraticGammaRatio β * regEqualLContinued t x y hz β := by sorry
