-- Prove2me | Theorems.hex_18.hex_22.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_solutionSlice_le_of_restart_affine_lp
-- name    : Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.solutionSlice_le_of_restart_affine_lp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:57.361917+00:00
-- url     : https://prove2.me/theorems/18223d5c-378a-5cde-aba4-c0b111bcd361
-- title:
--   Conditional explicit supremum bound shortly after a restart time from a uniform $L^P$ bound, for a chemotaxis system with linear flux on the unit interval
-- statement:
--   Let $\chi_0\in\mathbb R$, $\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$ and $\beta\ge 0$ be fixed parameters, and let $m>0$ be an exponent. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with homogeneous Neumann conditions at $x=0$ and $x=1$
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma}.
--   $$
--   Let $T>0$. A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold. (a) $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$. (b) For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$, with one-sided derivatives at the endpoints. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$. (c) The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$. (d) For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Put $\vartheta=\sum_{n\in\mathbb Z}e^{-n^{2}}$ and $K=\vartheta/\sqrt{\pi}$. For $P>1$ put $\kappa_P=\tfrac12+\tfrac1{2P}\in(\tfrac12,1)$ and $c_P=(\sqrt2\,K)^{1/P}\sqrt{2/\pi}$.
--
--   Assume the following.
--
--   1. $m=1$, and $(u,v)$ is a positive classical solution on $(0,T)$.
--
--   2. $t_0>0$ is a restart time and $h\ge 0$ is a window length with $t_0+h<T$.
--
--   3. $P>1$ satisfies $\gamma\le P$, and $C\in\mathbb R$ is a constant such that
--   $$
--   \int_0^1 u(\tau,z)^{P}\,dz\le C\qquad\text{for every }\tau\in(0,T).
--   $$
--
--   4. $r$ satisfies $0<r\le h\le 1$.
--
--   Then for every $x\in[0,1]$
--   $$
--   u(t_0+r,x)\le \bigl(K r^{-1/2}\bigr)^{1/P}(C+1)^{1/P}
--   +|\chi_0|\,c_P\,2\nu\,(C+1)^{1+1/P}\,\frac{r^{\,1-\kappa_P}}{1-\kappa_P}
--   +a\,K^{1/P}(C+1)^{1/P}\,\frac{r^{\,1-\frac1{2P}}}{1-\frac1{2P}} .
--   $$
--   The three terms on the right are, in order, a term of size $r^{-1/(2P)}$ coming from the $L^P$ bound, a chemotactic term proportional to $|\chi_0|\,\nu$, and a growth term proportional to $a$. The right-hand side depends only on $r$, $P$, $C$ and the parameters, and not on $x$.
--
--   The result is conditional on the assumed $L^P$ bound, which is uniform in time on $(0,T)$. It converts this integral bound into an explicit pointwise upper bound for the density at the time $t_0+r$, for an arbitrary restart time $t_0$ and a short time $r\le h\le 1$ after it, with quantitative dependence on $r$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainRestartedLpToSupBounds.lean, lines 463-567, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_22.hex_93.Def_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf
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

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf

theorem Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.solutionSlice_le_of_restart_affine_lp
    {p : CM2Params} {T a h r P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hm : p.m = 1) (hP : 1 < P) (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    intervalDomainLift (u (a + r)) x ≤
      (fullHeatShortConstant * r ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
          (C + 1) ^ (1 / P) +
        |p.χ₀| *
          (conjugateLpLinftyConstant P *
            ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / P)) *
            (r ^ (1 - conjugateLpLinftyTheta P) /
              (1 - conjugateLpLinftyTheta P))) +
        p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
          (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by sorry
