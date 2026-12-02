-- Prove2me | Theorems.hex_11.hex_b1.Thm_UnitaryProducts_Prose_chord_mem_slitPlane
-- name    : UnitaryProducts.Prose.chord_mem_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:44.598165+00:00
-- url     : https://prove2.me/theorems/11b10886-96bf-5e66-938f-05ba41cbb2e4
-- title:
--   Prose: chord mem slit Plane
-- statement:
--   Section 4, proof of the logarithm lemma: the whole chord stays off the cut.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L314-L318
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L314-L318

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open UnitaryProducts.Prose

theorem UnitaryProducts.Prose.chord_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 + u • (z - 1) ∈ Complex.slitPlane := by sorry
