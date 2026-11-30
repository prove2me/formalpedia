-- Prove2me | Theorems.hex_40.hex_44.Thm_Hadamard_entire_no_zeros_is_exp_polynomial
-- name    : Hadamard.entire_no_zeros_is_exp_polynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:48.768466+00:00
-- url     : https://prove2.me/theorems/4044a38c-534a-4026-a4b0-5861ea69a0f3
-- title:
--   Hadamard: entire no zeros is exp polynomial
-- statement:
--   **Step 1**: Entire functions without zeros are exponentials of polynomials
--
--   Prove this for entire function f(z) without zeros: by existence of logarithms
--   we know f(z) = e^{g(z)}.
--
--   We show g(z) is a polynomial (This involves the so-called Borel-Carathéodory
--   inequality).
--
--   Proof sketch:
--   1. Since f has no zeros and is entire, we can write f = e^g for some entire g
--   2. We have |f(z)| < exp(|z|^ρ) by finite order assumption
--   3. So e^{Re g(z)} < exp(|z|^ρ), thus Re g(z) < |z|^ρ
--   4. By polynomial_from_growth, g is a polynomial of degree ≤ ρ
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L2474-L2697
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L2474-L2697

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

theorem Hadamard.entire_no_zeros_is_exp_polynomial (f : ℂ → ℂ) (ρ : ℝ)
    (h_finite_order : hasFiniteOrder f)
    (h_order : order f = ρ)
    (h_no_zeros : ∀ z : ℂ, f z ≠ 0) :
  ∃ g : Polynomial ℂ, (∀ z, f z = exp (g.eval z)) ∧ (g.natDegree : ℝ) ≤ ρ := by sorry
