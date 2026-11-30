-- Prove2me | Theorems.hex_30.hex_ad.Thm_DirichletTransform_TwoVariable_regRSlit_firstQuadratic
-- name    : DirichletTransform.TwoVariable.regRSlit_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:17.954015+00:00
-- url     : https://prove2.me/theorems/30ad9308-70e9-5ac6-9e50-a12959245f0a
-- title:
--   Two Variable: reg RSlit first Quadratic
-- statement:
--   First quadratic transformation, with no restriction on the real parts of
--   the transformed mean squares and no Dirichlet-parameter exclusions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSlit.lean#L102-L129
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSlit.lean#L102-L129

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_05.hex_84.Def_Carlson_TwoVariable_QuadraticSlit
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regRSlit_firstQuadratic (t β x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonRSlit (2 * t) (pair β β) (pair x y) =
      quadraticGammaRatio β * regCarlsonRSlit t (pair (β + t) (1 / 2 - t))
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) := by sorry
