-- Prove2me | Theorems.hex_36.hex_23.Thm_DirichletTransform_TwoVariable_equalRContinued_secondQuadratic
-- name    : DirichletTransform.TwoVariable.equalRContinued_secondQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:00:37.885787+00:00
-- url     : https://prove2.me/theorems/36231638-4375-5fa6-90c3-59e3d533a6ad
-- title:
--   Two Variable: equal RContinued second Quadratic
-- statement:
--   Carlson 6.10-1 on the full common parameter domain of the ordinary functions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L263-L268
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L263-L268

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.equalRContinued_secondQuadratic (t β x y : ℂ) (hz : SecondQuadraticDomain x y)
    (_hβ : IsCarlsonGammaRegular (β + 1 / 2)) :
    equalRContinued t (x ^ 2) (y ^ 2) hz.1 β = Gamma (β + 1 / 2) * regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (2 * β + t) (1 / 2 - β - t)) := by sorry
