-- Prove2me | Theorems.hex_12.hex_61.Thm_DirichletTransform_TwoVariable_analyticOnNhd_equalRContinued
-- name    : DirichletTransform.TwoVariable.analyticOnNhd_equalRContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:58:04.452254+00:00
-- url     : https://prove2.me/theorems/1261b3cc-ca33-557b-8594-87e427e88c78
-- title:
--   Two Variable: analytic On Nhd equal RContinued
-- statement:
--   Analyticity of the ordinary equal-parameter function on Carlson's parameter domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L216-L225
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L216-L225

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

theorem DirichletTransform.TwoVariable.analyticOnNhd_equalRContinued (t x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (equalRContinued t x y hz) {β | IsCarlsonGammaRegular (β + 1 / 2)} := by sorry
