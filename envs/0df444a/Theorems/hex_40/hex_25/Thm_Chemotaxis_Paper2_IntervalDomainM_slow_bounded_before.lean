-- Prove2me | Theorems.hex_40.hex_25.Thm_Chemotaxis_Paper2_IntervalDomainM_slow_bounded_before
-- name    : Chemotaxis.Paper2.IntervalDomainM.slow_bounded_before
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:33.499463+00:00
-- url     : https://prove2.me/theorems/4025c01f-dd78-5084-a9dc-91b41f2b13d1
-- title:
--   Conditional uniform cell-density bound for sublinear chemotactic flux
-- statement:
--   Let $(u,v)$ be a classical solution with cell density $u$ and chemical concentration $v$ on the closed unit interval $[0,1]$ for $0<t<T$, where $T>0$ is the terminal time. The functions have classical regularity, with $u(t,x)>0$ and $v(t,x)\ge0$ for every such time $t$ and every spatial point $x\in[0,1]$. On $0<x<1$ they satisfy
--
--   $$
--   \partial_t u=\partial_{xx}u-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}\partial_x v\bigr)+u(A-bu^\alpha),\qquad 0=\partial_{xx}v-\mu v+\nu u^\gamma.
--   $$
--
--   Both spatial derivatives $\partial_x u$ and $\partial_x v$ vanish at $x=0$ and $x=1$ for $0<t<T$. The sensitivity coefficient $\chi_0$ is real, the density exponent $m$, logistic exponent $\alpha$, and production exponent $\gamma$ are positive, and the chemical decay and production coefficients $\mu$ and $\nu$ are positive. The growth coefficient $A$, damping coefficient $b$, and sensitivity exponent $\beta$ are nonnegative. The model parameter $N$ is a positive integer and does not enter the interval equations.
--
--   Let $u_0$ be a bounded continuous initial density on $[0,1]$ with $u_0(x)>0$ for $0<x<1$. Assume that for every tolerance $\varepsilon>0$ there exists $\delta>0$ such that for every $t$ with $0<t<\delta$, the supremum norm on $[0,1]$ satisfies $\|u(t,\cdot)-u_0\|_\infty<\varepsilon$. The bound is conditional on $A=0$ or $b>0$, together with $\beta\ge1$ and $m<1$. Then there exists a real constant $M$ such that for every $0<t<T$,
--
--   $$
--   \|u(t,\cdot)\|_\infty=\sup_{x\in[0,1]}|u(t,x)|\le M.
--   $$
--
--   The result gives a single upper bound for the spatial supremum norm of the cell density throughout the open existence interval, with the supremum taken over the closed spatial domain.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMSlowLinfBound.lean, lines 756-940, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.slow_bounded_before
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm1 : p.m < 1) :
    IsPaper2BoundedBefore intervalDomainM T u := by sorry
