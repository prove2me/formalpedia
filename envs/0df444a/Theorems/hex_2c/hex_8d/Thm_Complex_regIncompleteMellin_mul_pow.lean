-- Prove2me | Theorems.hex_2c.hex_8d.Thm_Complex_regIncompleteMellin_mul_pow
-- name    : Complex.regIncompleteMellin_mul_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:32.717509+00:00
-- url     : https://prove2.me/theorems/2c8d5ac5-0893-5eab-a426-28468874911e
-- title:
--   Complex: reg Incomplete Mellin mul pow
-- statement:
--   Mellin of `t ↦ t^k K t` is the Pochhammer shift of the Mellin of `K`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L404-L423
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L404-L423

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

theorem Complex.regIncompleteMellin_mul_pow {α : ℂ} {a : ℝ} (hα : 0 < α.re) (_ha : 0 < a)
    {K : ℝ → ℂ} (_hK : ContinuousOn K (Icc 0 a)) (k : ℕ) :
    regIncompleteMellin α a (fun t => (t : ℂ) ^ k * K t) =
      (ascPochhammer ℂ k).eval α * regIncompleteMellin (α + k) a K := by sorry
