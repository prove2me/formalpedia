-- Prove2me | Theorems.hex_19.hex_03.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_pair_inversion
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_pair_inversion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:10.897543+00:00
-- url     : https://prove2.me/theorems/1903efa8-85d1-5c7c-ba93-36e2a8925873
-- title:
--   Two Variable: reg Carlson RSlit pair inversion
-- statement:
--   Two-variable R-inversion with separate principal powers, valid on the full slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Inversion.lean#L45-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Inversion.lean#L45-L63

module
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_f9.hex_56.Def_Carlson_TwoVariable_R_Inversion
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_pair_inversion (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    regCarlsonRSlit t (pair u v) (pair x y) =
      x ^ (t + v) * y ^ (t + u) *
        regCarlsonRSlit (-u - v - t) (pair v u) (pair x y) := by sorry
