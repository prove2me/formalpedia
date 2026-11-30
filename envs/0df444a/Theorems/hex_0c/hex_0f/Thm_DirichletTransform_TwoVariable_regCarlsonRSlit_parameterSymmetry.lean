-- Prove2me | Theorems.hex_0c.hex_0f.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_parameterSymmetry
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_parameterSymmetry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:20:02.501574+00:00
-- url     : https://prove2.me/theorems/0c0f67ad-dbb0-5d8e-9641-67e57de0d257
-- title:
--   Two Variable: reg Carlson RSlit parameter Symmetry
-- statement:
--   Gauss numerator-parameter symmetry on the entire slit plane, with all
--   complex parameters allowed by reciprocal-Gamma regularization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L110-L132
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L110-L132

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_parameterSymmetry (a u v : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    regCarlsonRSlit (-a) (pair u v) (pair 1 w) =
      regCarlsonRSlit (-v) (pair (u + v - a) a) (pair 1 w) := by sorry
