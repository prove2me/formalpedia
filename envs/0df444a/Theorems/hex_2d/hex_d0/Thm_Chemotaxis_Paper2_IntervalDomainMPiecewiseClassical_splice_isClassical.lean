-- Prove2me | Theorems.hex_2d.hex_d0.Thm_Chemotaxis_Paper2_IntervalDomainMPiecewiseClassical_splice_isClassical
-- name    : Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical.splice_isClassical
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:37.363142+00:00
-- url     : https://prove2.me/theorems/2dd0e0ee-0271-5676-a724-b4384d33f918
-- title:
--   Conditional gluing of time shifted classical Neumann solutions
-- statement:
--   Fix a positive integer model parameter $N$ and real coefficients and exponents for the chemotaxis system on $[0,1]$. The flux exponent is $m>0$, the sensitivity exponent is $\beta\ge0$, and the chemotactic coefficient $\chi_0$ has no sign restriction. The logistic growth and damping coefficients are $a,b\ge0$, and the damping exponent is $\alpha>0$. The chemical removal coefficient $\mu$, production coefficient $\nu$, and production exponent $\gamma$ are positive.
--
--   For a positive horizon, a classical solution consists of a population density $u$ and a chemical concentration $v$ that are spatially $C^2$ on $(0,1)$ at each interior time and temporally $C^1$ at each fixed point of $[0,1]$ on the open time interval. At every interior time, $u>0$ and $v\ge0$ on $[0,1]$. On $(0,1)$ the equations are $\partial_t u=\partial_{xx}u-\chi_0\partial_x[u^m(1+v)^{-\beta}\partial_xv]+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. At $x=0$ and $x=1$ both fields have zero outward normal derivative. Here $t$ is time, $x$ is position, and $\partial_t$, $\partial_x$, and $\partial_{xx}$ denote time, first spatial, and second spatial differentiation.
--
--   Let $T_1,T_2>0$ be real horizons and let $\tau$ be a real shift with $0<\tau<T_1$. For $i=1,2$, let $(u_i,v_i)$ be a classical solution with horizon $T_i$ for the same parameters, with both fields defined for all real times on $[0,1]$. Assume that for every real $s$ with $\tau<s<T_1$ and every $x\in[0,1]$, both $u_1(s,x)=u_2(s-\tau,x)$ and $v_1(s,x)=v_2(s-\tau,x)$ hold. Define the glued pair $(u_*,v_*)$ for every real $t$ and every $x\in[0,1]$ by
--   $$
--   (u_*,v_*)(t,x)=\begin{cases}
--   (u_1,v_1)(t,x) & \text{if }t<T_1,\\
--   (u_2,v_2)(t-\tau,x) & \text{if }t\ge T_1.
--   \end{cases}
--   $$
--   Conditional on the stated agreement, for every real target horizon $T_*$ with $0<T_*\le\tau+T_2$, the glued pair is a classical solution with horizon $T_*$ in the sense specified above.
--
--   The result gives a single classical solution on each permitted open time interval, including classical regularity and the equations at the switching time whenever that time lies inside the interval.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMPiecewiseClassical.lean, lines 87-393, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical.splice_isClassical
    (p : CM2Params) {T₁ T₂ τ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hτ : 0 < τ) (hτT₁ : τ < T₁)
    {u₁ v₁ u₂ v₂ u' v' : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (hovU : ∀ s, τ < s → s < T₁ → ∀ x, u₁ s x = u₂ (s - τ) x)
    (hovV : ∀ s, τ < s → s < T₁ → ∀ x, v₁ s x = v₂ (s - τ) x)
    (hu'def : ∀ t x, u' t x = if t < T₁ then u₁ t x else u₂ (t - τ) x)
    (hv'def : ∀ t x, v' t x = if t < T₁ then v₁ t x else v₂ (t - τ) x)
    {T' : ℝ} (hT' : 0 < T') (hT'le : T' ≤ τ + T₂) :
    IsPaper2ClassicalSolution intervalDomainM p T' u' v' := by sorry
