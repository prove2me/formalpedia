-- Prove2me | Theorems.hex_27.hex_63.Thm_Chemotaxis_Paper1_volterra_const_invSqrt_profile_bound_of_bddAbove
-- name    : Chemotaxis.Paper1.volterra_const_invSqrt_profile_bound_of_bddAbove
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:33.85215+00:00
-- url     : https://prove2.me/theorems/27635f6e-6b95-566d-b19f-75874839b4e7
-- title:
--   Conditional Volterra bound with an inverse square root kernel
-- statement:
--   Let $H>0$ be the upper endpoint of the interval and let $x$ be a real-valued function on $\mathbb R$ that is nonnegative on $(0,H]$. Let $A_0,A_1\ge 0$ be the coefficients of the singular and constant source terms, let $F\ge 0$ scale the forcing term, and let $C_0,C_1\ge 0$ be the coefficients of the constant and singular kernel terms. For every $r\in(0,H]$, assume that both $x(s)$ and $(r-s)^{-1/2}x(s)$ are Lebesgue integrable in $s$ on the interval from $0$ to $r$, and that
--   $$
--   x(r)\le A_0r^{-1/2}+A_1+F(C_0r+2C_1\sqrt r)+\int_0^r\bigl(C_0+C_1(r-s)^{-1/2}\bigr)x(s)\,ds.
--   $$
--   Assume that $2C_0H+\pi C_1\sqrt H<1$ and that the set of values $\sqrt r\,x(r)$ for $0<r\le H$ is bounded above. Under these assumptions,
--   $$
--   \sqrt r\,x(r)\le\frac{A_0+A_1\sqrt H+F(C_0H^{3/2}+2C_1H)}{1-(2C_0H+\pi C_1\sqrt H)}\qquad (0<r\le H).
--   $$
--
--   This conditional estimate replaces the assumed finite upper bound on the rescaled profile by an explicit bound in terms of the interval length and the coefficients of the Volterra inequality.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularitySelfVolterraBdd.lean, lines 61-257, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open MeasureTheory Set
open scoped Interval

theorem Chemotaxis.Paper1.volterra_const_invSqrt_profile_bound_of_bddAbove
    {H A0 A1 F C0 C1 : ℝ} {x : ℝ → ℝ}
    (hH : 0 < H)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hF : 0 ≤ F)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hx_nonneg : ∀ r ∈ Set.Ioc (0 : ℝ) H, 0 ≤ x r)
    (hx_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable x volume 0 r)
    (hconv_int : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      IntervalIntegrable
        (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) * x s) volume 0 r)
    (hineq : ∀ r ∈ Set.Ioc (0 : ℝ) H,
      x r ≤ A0 * r ^ (-(1 / 2 : ℝ)) + A1 +
        F * (C0 * r + 2 * C1 * Real.sqrt r) +
        ∫ s in (0 : ℝ)..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * x s)
    (hsmall : 2 * C0 * H + Real.pi * C1 * Real.sqrt H < 1)
    (hBdd : BddAbove
      ((fun r : ℝ => Real.sqrt r * x r) '' Set.Ioc (0 : ℝ) H)) :
    ∀ r ∈ Set.Ioc (0 : ℝ) H,
      Real.sqrt r * x r ≤
        (A0 + A1 * Real.sqrt H +
          F * (C0 * H ^ (3 / 2 : ℝ) + 2 * C1 * H)) /
        (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H)) := by sorry
