-- Prove2me | Theorems.hex_24.hex_90.Thm_DifferentiableOn_analyticOnNhd_finiteDimensional
-- name    : DifferentiableOn.analyticOnNhd_finiteDimensional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:21:45.071246+00:00
-- url     : https://prove2.me/theorems/2490338f-cd60-574d-bca2-cd22b9bab702
-- title:
--   Differentiable On: analytic On Nhd finite Dimensional
-- statement:
--   Complex differentiability on an open finite-dimensional domain implies analyticity.
--   No choice of coordinates occurs in the statement.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L79-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L79-L88

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
set_option autoImplicit true
@[expose] public section
public section
open Set
open scoped Classical
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem DifferentiableOn.analyticOnNhd_finiteDimensional {U : Set E} {f : E → F}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) : AnalyticOnNhd ℂ f U := by sorry
