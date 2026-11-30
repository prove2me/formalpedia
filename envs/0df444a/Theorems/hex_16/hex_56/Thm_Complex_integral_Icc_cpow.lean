-- Prove2me | Theorems.hex_16.hex_56.Thm_Complex_integral_Icc_cpow
-- name    : Complex.integral_Icc_cpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:26.727314+00:00
-- url     : https://prove2.me/theorems/165647f2-5ee8-52e3-bc04-f837d58a01bf
-- title:
--   Complex: integral Icc cpow
-- statement:
--   The integral of `t^{β-1}` on `[0, a]` for `0 < re β`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L136-L143
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L136-L143

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex

theorem Complex.integral_Icc_cpow {β : ℂ} {a : ℝ} (hβ : 0 < β.re) (ha : 0 < a) :
    (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (β - 1)) = (a : ℂ) ^ β / β := by sorry
