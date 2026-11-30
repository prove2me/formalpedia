-- Prove2me | Theorems.hex_20.hex_b2.Thm_DirichletTransform_hasDerivAt_positiveCpow
-- name    : DirichletTransform.hasDerivAt_positiveCpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:03.995114+00:00
-- url     : https://prove2.me/theorems/20b2db19-72b6-57b0-80a0-f49db1ba75db
-- title:
--   Dirichlet Transform: has Deriv At positive Cpow
-- statement:
--   The Dirichlet Transform construction uses the has Deriv At positive Cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L43-L75
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean#L43-L75

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform

theorem DirichletTransform.hasDerivAt_positiveCpow {a : ℂ} (ha : 1 < a.re) (x : ℝ) :
    HasDerivAt (positiveCpow a) (a * positiveCpow (a - 1) x) x := by sorry
