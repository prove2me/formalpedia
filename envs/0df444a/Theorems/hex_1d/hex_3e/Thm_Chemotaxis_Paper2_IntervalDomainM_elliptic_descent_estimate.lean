-- Prove2me | Theorems.hex_1d.hex_3e.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_descent_estimate
-- name    : Chemotaxis.Paper2.IntervalDomainM.elliptic_descent_estimate
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:57.147702+00:00
-- url     : https://prove2.me/theorems/1d3ebe1f-5e12-58e9-8531-816683acb614
-- title:
--   Conditional weighted elliptic descent estimate
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution on the unit interval for $0<t<T$, where $t$ is time and $x\in[0,1]$ is position. Assume $u>0$ and $v\ge 0$ on the closed interval. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints for $0<t<T$. Subscripts and $\partial_x$ denote partial derivatives. The model includes a positive integer parameter $N$ that does not enter these interval equations. The reaction coefficients are $a,b\ge 0$, with $\alpha>0$ the damping exponent. The chemical decay and production coefficients are $\mu,\nu>0$, with $\gamma>0$ the production exponent. The density exponent in the chemotactic flux is $m>0$, the sensitivity exponent is $\beta\ge 0$, and the sensitivity amplitude is the real parameter $\chi_0$.
--
--   Fix any $t$ with $0<t<T$. The estimate is conditional on $\beta\ge 1$ and on the real density weight exponent $r>0$. Set $U(x)=u(t,x)$ and $V(x)=v(t,x)$, with primes denoting spatial derivatives. For a real argument $s\ge 0$ define $\Theta(s)=s^s(1+s)^{-(1+s)}$, with $\Theta(0)=1$. Then
--   $$
--   \int_0^1 U^r|V'|^2(1+V)^{-2\beta}\,dx
--   \le \frac{r}{\beta}\int_0^1 U^{r-1}|U'||V'|(1+V)^{-\beta}\,dx
--   +\frac{\mu\Theta(\beta-1)}{\beta}\int_0^1 U^r\,dx.
--   $$
--
--   The estimate bounds the squared chemical gradient weighted by $(1+V)^{-2\beta}$ in terms of an absolute mixed gradient integral with weight $(1+V)^{-\beta}$ and a density power integral at the same time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMFiniteDescent.lean, lines 397-528, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ff.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainMFiniteDescent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem Chemotaxis.Paper2.IntervalDomainM.elliptic_descent_estimate
    {p : CM2Params} {T t r : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 1 ≤ p.β) (hr : 0 < r) :
    descentVGradient r (2 * p.β) u v t ≤
      (r / p.β) * descentMixed r p.β u v t +
        (p.μ * Theta_beta (p.β - 1) / p.β) *
          (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ r) := by sorry
