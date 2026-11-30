-- Prove2me | Theorems.hex_14.hex_90.Thm_Complex_taylorWithinEval_eq_sum_cpow
-- name    : Complex.taylorWithinEval_eq_sum_cpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:35.983048+00:00
-- url     : https://prove2.me/theorems/14906094-79c4-4ba1-a4c1-c4d752978276
-- title:
--   Complex: taylor Within Eval eq sum cpow
-- statement:
--   The Taylor polynomial of order `n` as a sum of monomials.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L426-L434
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L426-L434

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

theorem Complex.taylorWithinEval_eq_sum_cpow {n : ℕ} (K : ℝ → ℂ) (a t : ℝ) :
    taylorWithinEval K n (Icc (0 : ℝ) a) 0 t =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) * (t : ℂ) ^ k := by sorry
