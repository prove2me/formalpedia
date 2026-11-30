-- Prove2me | Theorems.hex_1f.hex_7f.Thm_Hadamard_cauchy_estimate_iteratedDeriv_at_zero
-- name    : Hadamard.cauchy_estimate_iteratedDeriv_at_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:16.587382+00:00
-- url     : https://prove2.me/theorems/1f7fd079-bb44-4b4b-a2bf-f39a3b92ac8f
-- title:
--   Hadamard: cauchy estimate iterated Deriv at zero
-- statement:
--   Cauchy estimates at the origin for higher derivatives.
--
--   If `g` is complex-differentiable on the open disk of radius `R > 0` and continuous on its
--   closure, and `‖g z‖ ≤ M` for every `z` on the circle `‖z‖ = R`, then for all `n ≥ 0` we have
--     `‖iteratedDeriv n g 0‖ ≤ n! * M / R^n`.
--
--   We combine the Cauchy integral representation for the power series coefficients
--   (`DiffContOnCl.hasFPowerSeriesOnBall`) with the norm bound on the circle
--   (`norm_cauchyPowerSeries_le`) and relate the coefficient to the iterated derivative via
--   `HasFPowerSeriesOnBall.factorial_smul`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L657-L763
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L657-L763

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard

theorem Hadamard.cauchy_estimate_iteratedDeriv_at_zero
    (g : ℂ → ℂ) {R M : ℝ}
    (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ M) :
    ∀ n : ℕ, ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / R^n := by sorry
