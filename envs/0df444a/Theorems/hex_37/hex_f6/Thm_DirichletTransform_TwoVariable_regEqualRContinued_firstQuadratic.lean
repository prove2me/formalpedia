-- Prove2me | Theorems.hex_37.hex_f6.Thm_DirichletTransform_TwoVariable_regEqualRContinued_firstQuadratic
-- name    : DirichletTransform.TwoVariable.regEqualRContinued_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:33:40.599882+00:00
-- url     : https://prove2.me/theorems/37f6bd0f-244b-5f98-97a2-8ce65800c2b2
-- title:
--   Two Variable: reg Equal RContinued first Quadratic
-- statement:
--   First quadratic transformation with the natural equal-parameter regularization.
--   Unlike the general `Γ(2β)` regularization, this loses no information at integral `β`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L158-L163
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L158-L163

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

theorem DirichletTransform.TwoVariable.regEqualRContinued_firstQuadratic (t β x y : ℂ) (hz : FirstQuadraticDomain x y) :
    regEqualRContinued (2 * t) x y hz.1 β = regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (β + t) (1 / 2 - t)) := by sorry
