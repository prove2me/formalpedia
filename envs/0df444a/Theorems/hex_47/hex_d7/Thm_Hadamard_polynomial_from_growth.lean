-- Prove2me | Theorems.hex_47.hex_d7.Thm_Hadamard_polynomial_from_growth
-- name    : Hadamard.polynomial_from_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:11.387995+00:00
-- url     : https://prove2.me/theorems/47d700c1-dee9-48b6-a9c2-bad73fa0910e
-- title:
--   Hadamard: polynomial from growth
-- statement:
--   **Theorem 2.3**: If Re g(z) = O(r^ρ), then g is a polynomial of degree ≤ ρ
--
--   Theorem 2.3. Let g: ℂ → ℂ be entire. If for all ε > 0 there exists a sequence
--   {rₙ} with rₙ → ∞ such that Re g(z) < r^{ρ+ε} whenever |z| = rₙ, then g(z) is
--   a polynomial of degree ≤ ρ.
--
--   Theorem 2.3 is equivalent to saying: if for all ε > 0 there exists some rₙ → ∞
--   such that Re g(z) < rₙ^{ρ+ε} whenever |z| = rₙ, then g(z) is a polynomial of
--   degree at most ρ. The sequence rₙ is necessary to avoid weird behavior at
--   particular radii in applications.
--
--   Proof. By the Borel-Carathéodory inequality, for 0 < r < R,
--     max_{|z|≤r} |g(z)| ≤ (2r)/(R-r) · max_{|z|=R} Re g(z) + |g(0)|
--
--   By Liouville's Theorem (the souped-up version) g(z) must be a polynomial
--   of degree less than or equal to ρ.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L782-L1100
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L782-L1100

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

theorem Hadamard.polynomial_from_growth (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h_entire : Differentiable ℂ g)
    (h_growth : ∀ ε > 0, ∃ r_seq : ℕ → ℝ, Filter.Tendsto r_seq Filter.atTop Filter.atTop ∧
                ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = r_seq n → (g z).re < ‖z‖^(ρ + ε)) :
  ∃ p : Polynomial ℂ, (∀ z, g z = p.eval z) ∧ (p.natDegree : ℝ) ≤ ρ := by sorry
