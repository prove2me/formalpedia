-- Prove2me | Theorems.hex_04.hex_a0.Thm_DirichletTransform_TwoVariable_isRegEqualRContinuation_firstQuadratic
-- name    : DirichletTransform.TwoVariable.isRegEqualRContinuation_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:28.154253+00:00
-- url     : https://prove2.me/theorems/04a02182-3943-57cf-aa9f-57f5d46c8a04
-- title:
--   Two Variable: is Reg Equal RContinuation first Quadratic
-- statement:
--   The first transformed regularized function gives the entire equal-parameter family.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L59-L69
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L59-L69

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

theorem DirichletTransform.TwoVariable.isRegEqualRContinuation_firstQuadratic (t x y : ℂ) (hz : FirstQuadraticDomain x y) :
    IsRegEqualRContinuation (2 * t) x y (fun β => regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (β + t) (1 / 2 - t))) := by sorry
