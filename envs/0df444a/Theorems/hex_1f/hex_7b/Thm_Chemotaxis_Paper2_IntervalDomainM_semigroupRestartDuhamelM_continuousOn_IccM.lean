-- Prove2me | Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
-- name    : Chemotaxis.Paper2.IntervalDomainM.semigroupRestartDuhamelM_continuousOn_IccM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:32.946037+00:00
-- url     : https://prove2.me/theorems/1f7b4988-4359-524d-99d7-20261795f9c2
-- title:
--   Spatial continuity of the three-term Duhamel expression on a restart window for a chemotaxis system on the unit interval
-- statement:
--   Let $\chi_0\in\mathbb R$, $\alpha,\gamma,m,\mu,\nu>0$, $a,b\ge 0$ and $\beta\ge 0$ be parameters.
--
--   On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Big(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Big)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here $\chi_0$ is the chemotactic sensitivity, $m$ the exponent of the density in the flux, $\beta$ the saturation exponent of the signal, $a$ and $b$ the growth and crowding rates, $\alpha$ the crowding exponent, $\mu$ the signal decay rate, $\nu$ the signal production rate and $\gamma$ the production exponent.
--
--   For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives. The functions $u$, $v$, $u_t$ and $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Let $(u,v)$ be a positive classical solution on $(0,T)$. Let $t_0>0$ be a restart time and $h\ge 0$ a window length with $t_0+h<T$, and let $r$ satisfy $0<r\le h$.
--
--   The expression below is built from the following objects. Let $G_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$ be the heat kernel on $\mathbb R$ and let
--   $$
--   K_t(x,y)=\sum_{k\in\mathbb Z}\big(G_t(x-y+2k)+G_t(x+y+2k)\big)
--   $$
--   be the Neumann heat kernel of $[0,1]$ obtained by the method of images. For a function $f$ on $[0,1]$ put
--   $$
--   (S(t)f)(x)=\int_0^1K_t(x,y)f(y)\,dy,\qquad (B(t)Q)(x)=-\int_0^1\partial_yK_t(x,y)\,Q(y)\,dy.
--   $$
--   Let $c(x)=\max\{0,\min\{1,x\}\}$ be the projection of $\mathbb R$ onto $[0,1]$. For $w\in\{u,v\}$ and real $s,x$ put $\tilde w(s,x)=w\big(t_0+\min\{h,\max\{0,s\}\},\,c(x)\big)$, so that $\tilde w(s,\cdot)$ is the solution slice at time $t_0+s$ for $0\le s\le h$. Define the reconstructed signal gradient, the chemotactic flux and the logistic source on the window by
--   $$
--   g(s,x)=\int_0^{c(x)}\big(\mu\,\tilde v(s,y)-\nu\,\tilde u(s,y)^{\gamma}\big)\,dy,\qquad
--   F(s,x)=\frac{\tilde u(s,x)^{m}\,g(s,x)}{(1+\tilde v(s,x))^{\beta}},\qquad
--   L(s,x)=\tilde u(s,x)\big(a-b\,\tilde u(s,x)^{\alpha}\big).
--   $$
--
--   Define for real $x$ the three-term expression
--   $$
--   R_r(x)=\big(S(r)\,u(t_0,\cdot)\big)(x)-\chi_0\int_0^{r}\big(B(r-s)F(s,\cdot)\big)(x)\,ds+\int_0^{r}\big(S(r-s)L(s,\cdot)\big)(x)\,ds .
--   $$
--   Then
--   $$
--   x\mapsto R_r(x)\ \text{ is continuous on }[0,1].
--   $$
--   The statement concerns this expression only and does not assert that it coincides with $u(t_0+r,\cdot)$.
--
--   The result is a spatial regularity statement for the free heat term, the chemotactic Duhamel term and the logistic Duhamel term assembled from the values of a positive classical solution on a restart window. It holds for every restart time $t_0>0$, every window length $h\ge0$ with $t_0+h<T$ and every relative time $r\in(0,h]$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMClassicalRestartPointwise.lean, lines 205-279, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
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
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.IntervalDomainM.semigroupRestartDuhamelM_continuousOn_IccM
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr0 : 0 < r) (hrh : r ≤ h) :
    ContinuousOn (semigroupRestartDuhamelM p a h u v r) (Icc (0 : ℝ) 1) := by sorry
