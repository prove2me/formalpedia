-- Prove2me | Theorems.hex_12.hex_32.Thm_Complex_regIncompleteMellin_add
-- name    : Complex.regIncompleteMellin_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:37.099575+00:00
-- url     : https://prove2.me/theorems/123238f4-ff4d-4a3a-90fe-43cf94638c0e
-- title:
--   Complex: reg Incomplete Mellin add
-- statement:
--   Linearity of the regularized incomplete Mellin transform in the integrand.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L379-L393
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L379-L393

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

theorem Complex.regIncompleteMellin_add {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 ≤ a)
    {K L : ℝ → ℂ} (hK : ContinuousOn K (Icc 0 a)) (hL : ContinuousOn L (Icc 0 a)) :
    regIncompleteMellin α a (fun t => K t + L t) =
      regIncompleteMellin α a K + regIncompleteMellin α a L := by sorry
