-- Prove2me | Theorems.hex_23.hex_26.Thm_Complex_regIncompleteMellin_eq_taylor_peano
-- name    : Complex.regIncompleteMellin_eq_taylor_peano
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:51.411843+00:00
-- url     : https://prove2.me/theorems/23268ee6-ec1b-4faa-a9a8-25417b8c869f
-- title:
--   Complex: reg Incomplete Mellin eq taylor peano
-- statement:
--   Native identity: the incomplete Mellin of a `C^N` integrand is the explicit Mellin of its
--   Taylor polynomial plus a Pochhammer-shifted Mellin of the Peano remainder.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L438-L547
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L438-L547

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

theorem Complex.regIncompleteMellin_eq_taylor_peano {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a)
    {K : ℝ → ℂ} (hK : ContDiffOn ℝ N K (Icc 0 a)) {α : ℂ} (hα : 0 < α.re) :
    regIncompleteMellin α a K =
      (∑ k ∈ Finset.range N,
        ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
          ((a : ℂ) ^ (α + k) * (ascPochhammer ℂ k).eval α * (Gamma (α + k + 1))⁻¹)) +
      (ascPochhammer ℂ N).eval α *
        regIncompleteMellin (α + N) a (mellinPeanoRemainder N a K) := by sorry
