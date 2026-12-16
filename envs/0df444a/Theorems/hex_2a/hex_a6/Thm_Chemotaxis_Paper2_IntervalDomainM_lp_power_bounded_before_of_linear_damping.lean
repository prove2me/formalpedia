-- Prove2me | Theorems.hex_2a.hex_a6.Thm_Chemotaxis_Paper2_IntervalDomainM_lp_power_bounded_before_of_linear_damping
-- name    : Chemotaxis.Paper2.IntervalDomainM.lp_power_bounded_before_of_linear_damping
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:01.112242+00:00
-- url     : https://prove2.me/theorems/2aa6b471-26f7-5e92-aa13-3644e14141d9
-- title:
--   Conditional uniform power-integral bound under linear energy damping
-- statement:
--   Let $(u,v)$ be a classical solution with cell density $u$ and chemical concentration $v$ on the closed unit interval $[0,1]$ for $0<t<T$, where $T>0$ is the terminal time. The functions have classical regularity, with $u(t,x)>0$ and $v(t,x)\ge0$ for every such time $t$ and every spatial point $x\in[0,1]$. On $0<x<1$ they satisfy
--
--   $$
--   \partial_t u=\partial_{xx}u-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}\partial_x v\bigr)+u(A-bu^\alpha),\qquad 0=\partial_{xx}v-\mu v+\nu u^\gamma.
--   $$
--
--   Both spatial derivatives $\partial_x u$ and $\partial_x v$ vanish at $x=0$ and $x=1$ for $0<t<T$. The sensitivity coefficient $\chi_0$ is real, the density exponent $m$, logistic exponent $\alpha$, and production exponent $\gamma$ are positive, and the chemical decay and production coefficients $\mu$ and $\nu$ are positive. The growth coefficient $A$, damping coefficient $b$, and sensitivity exponent $\beta$ are nonnegative. The model parameter $N$ is a positive integer and does not enter the interval equations.
--
--   Let $u_0$ be a bounded continuous initial density on $[0,1]$ with $u_0(x)>0$ for $0<x<1$. Assume that for every tolerance $\varepsilon>0$ there exists $\delta>0$ such that for every $t$ with $0<t<\delta$, the supremum norm on $[0,1]$ satisfies $\|u(t,\cdot)-u_0\|_\infty<\varepsilon$. For a real exponent $p>1$, set $E(t)=\int_0^1|u(t,x)|^p\,dx$. The bound is conditional on the inequality $p^{-1}E'(t)+BE(t)\le D$ for every $0<t<T$, where $E'$ is the time derivative, $B>0$ is a damping coefficient, and $D$ is a real upper bound for the right-hand side. Then there exists a real constant $C$ such that for every $0<t<T$,
--
--   $$
--   \int_0^1 u(t,x)^p\,dx\le C.
--   $$
--
--   The result converts linear differential damping of the $p$th-power energy into a single upper bound for the spatial power integral over the entire open existence interval.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMCriticalLpBootstrap.lean, lines 34-182, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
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
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.lp_power_bounded_before_of_linear_damping
    {p : CM2Params} {T pExp B D : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hp : 1 < pExp) (hB : 0 < B)
    (hdamp : ∀ t, 0 < t → t < T →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        B * intervalDomainLpEnergy pExp u t ≤ D) :
    LpPowerBoundedBefore intervalDomainM pExp T u := by sorry
