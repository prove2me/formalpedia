-- Prove2me | Theorems.hex_45.hex_9c.Thm_DifferentiableOn_analyticOnNhd_pi
-- name    : DifferentiableOn.analyticOnNhd_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:22:01.333265+00:00
-- url     : https://prove2.me/theorems/459c3d6b-c3a0-42b0-8b7d-5c0ec6ae4486
-- title:
--   Differentiable On: analytic On Nhd pi
-- statement:
--   A complex Fréchet-differentiable map on an open subset of a finite complex coordinate
--   space is analytic there.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L49-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean#L49-L62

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
variable {ι F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem DifferentiableOn.analyticOnNhd_pi {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) : AnalyticOnNhd ℂ f U := by sorry
