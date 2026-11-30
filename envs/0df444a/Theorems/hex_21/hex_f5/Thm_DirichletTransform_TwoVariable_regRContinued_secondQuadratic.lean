-- Prove2me | Theorems.hex_21.hex_f5.Thm_DirichletTransform_TwoVariable_regRContinued_secondQuadratic
-- name    : DirichletTransform.TwoVariable.regRContinued_secondQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:43.812855+00:00
-- url     : https://prove2.me/theorems/21f58aee-25a0-53b3-8d14-abad0d9c5119
-- title:
--   Two Variable: reg RContinued second Quadratic
-- statement:
--   Second quadratic transformation, entire in both parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L121-L137
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L121-L137

module
public import Definitions.hex_7a.hex_a6.Def_Carlson_TwoVariable_Quadratic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regRContinued_secondQuadratic (t β x y : ℂ) (hz : SecondQuadraticDomain x y) :
    regCarlsonRContinued t (pair (x ^ 2) (y ^ 2)) hz.1 (pair β β) =
      quadraticGammaRatio β * regCarlsonRContinued t
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
        (pair (2 * β + t) (1 / 2 - β - t)) := by sorry
