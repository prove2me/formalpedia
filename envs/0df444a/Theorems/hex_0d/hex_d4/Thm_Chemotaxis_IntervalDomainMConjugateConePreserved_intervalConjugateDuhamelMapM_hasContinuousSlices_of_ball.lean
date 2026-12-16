-- Prove2me | Theorems.hex_0d.hex_d4.Thm_Chemotaxis_IntervalDomainMConjugateConePreserved_intervalConjugateDuhamelMapM_hasContinuousSlices_of_ball
-- name    : Chemotaxis.IntervalDomainMConjugateConePreserved.intervalConjugateDuhamelMapM_hasContinuousSlices_of_ball
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:07:42.712552+00:00
-- url     : https://prove2.me/theorems/0dd4eced-fae4-55bb-b20e-bb140d2d5db2
-- title:
--   Conditional spatial continuity of the Duhamel map of a chemotaxis system on the unit interval under uniform flux and source bounds
-- statement:
--   Let $m,\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with homogeneous Neumann conditions at $x=0$ and $x=1$
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma}.
--   $$
--
--   For $t>0$ let $G_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$ be the heat kernel on $\mathbb R$ and let
--   $$
--   K_t(x,y)=\sum_{k\in\mathbb Z}\bigl(G_t(x-y+2k)+G_t(x+y+2k)\bigr),\qquad x,y\in\mathbb R,
--   $$
--   be the Neumann heat kernel of $[0,1]$ obtained by the method of images. For $f:\mathbb R\to\mathbb R$ put $(S(t)f)(x)=\int_0^1K_t(x,y)f(y)\,dy$ and $(B(t)f)(x)=-\int_0^1\partial_yK_t(x,y)\,f(y)\,dy$. For a function $g$ on $[0,1]$ write $\tilde g:\mathbb R\to\mathbb R$ for its extension by zero.
--
--   For $f$ on $[0,1]$ let $c_0(f)=\int_0^1f(y)\,dy$ and $c_k(f)=2\int_0^1f(y)\cos(k\pi y)\,dy$ for $k\ge1$ be its cosine coefficients. For a function $w$ on $[0,1]$ define the signal profile and its spatial derivative by
--   $$
--   R[w](x)=\sum_{k\ge0}\frac{c_k(\nu w^{\gamma})}{\mu+k^2\pi^2}\cos(k\pi x),\qquad R'[w](x)=-\sum_{k\ge0}\frac{c_k(\nu w^{\gamma})}{\mu+k^2\pi^2}\,k\pi\sin(k\pi x),
--   $$
--   so that $R[w]$ is the Neumann solution of $-v''+\mu v=\nu w^{\gamma}$ on $[0,1]$ and $R'[w]$ is its derivative. Define for all $y\in\mathbb R$ the chemotactic flux and the logistic source by
--   $$
--   Q[w](y)=\frac{\tilde w(y)^{m}\,R'[w](y)}{\bigl(1+\widetilde{R[w]}(y)\bigr)^{\beta}},\qquad L[w](y)=\tilde w(y)\bigl(a-b\,\tilde w(y)^{\alpha}\bigr).
--   $$
--   Both vanish outside $[0,1]$. No sign condition on $w$ is imposed, and powers of real numbers are understood through the standard extension of the real power function. For $u_0:[0,1]\to\mathbb R$ and a trajectory $w:\mathbb R\times[0,1]\to\mathbb R$ with time slices $w(s,\cdot)$ define the Duhamel map
--   $$
--   \Phi[w](t,x)=(S(t)\tilde u_0)(x)-\chi_0\int_0^t\bigl(B(t-s)\,Q[w(s,\cdot)]\bigr)(x)\,ds+\int_0^t\bigl(S(t-s)\,L[w(s,\cdot)]\bigr)(x)\,ds ,
--   $$
--   which is the right-hand side of the integral formulation $u=\Phi[u]$ of the system above.
--
--   Let $T,B_0,C_Q,C_L\in\mathbb R$ and let $u_0:[0,1]\to\mathbb R$. Assume the following.
--
--   1. $B_0\ge 0$ and $C_L\ge 0$.
--
--   2. $|\tilde u_0(y)|\le B_0$ for every $y\in\mathbb R$, and $\tilde u_0$ is Borel measurable.
--
--   3. The trajectory $w:\mathbb R\times[0,1]\to\mathbb R$ is arbitrary, except that the functions $(s,y)\mapsto Q[w(s,\cdot)](y)$ and $(s,y)\mapsto L[w(s,\cdot)](y)$ are Borel measurable on $\mathbb R^2$.
--
--   4. For every $s\in(0,T]$ the flux $Q[w(s,\cdot)]$ is Lebesgue integrable on $[0,1]$. For every real $s$ the source $L[w(s,\cdot)]$ is Lebesgue measurable on $[0,1]$.
--
--   5. For every $s\in(0,T]$ and every $y\in\mathbb R$ one has $|Q[w(s,\cdot)](y)|\le C_Q$ and $|L[w(s,\cdot)](y)|\le C_L$.
--
--   Then for every $t\in(0,T]$ the function
--   $$
--   x\longmapsto \Phi[w](t,x)
--   $$
--   is continuous on $[0,1]$.
--
--   The result is conditional on the uniform bounds and the measurability of the flux and the source along the trajectory $w$. It shows that the Duhamel map sends every trajectory with these properties to a trajectory whose time slices are continuous in space, although no continuity or regularity is assumed for $w$ itself. This is the slice-continuity property needed to let the map act on a set of trajectories with continuous slices in a fixed-point argument for the integral formulation.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateConePreserved.lean, lines 43-129, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_29.hex_d0.Def_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator intervalConjugateKernelOperator_abs_le)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant)
variable {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.IntervalDomainMConjugateConePreserved.intervalConjugateDuhamelMapM_hasContinuousSlices_of_ball
    {T B0 CQ CL : ℝ} (hB0 : 0 ≤ B0) (hCL : 0 ≤ CL)
    (hLift_bound : ∀ y, |intervalDomainLift u₀ y| ≤ B0)
    (hLift_meas : Measurable (intervalDomainLift u₀))
    {w : ℝ → intervalDomainPoint → ℝ}
    (hQ_meas : Measurable (Function.uncurry (fun s y => chemFluxMLifted p (w s) y)))
    (hL_meas : Measurable (Function.uncurry (fun s y => logisticLifted p (w s) y)))
    (hQ_slice_int : ∀ s, 0 < s → s ≤ T →
      Integrable (chemFluxMLifted p (w s)) (intervalMeasure 1))
    (hL_slice_meas : ∀ s, AEStronglyMeasurable (logisticLifted p (w s)) (intervalMeasure 1))
    (hQ_bound : ∀ s, 0 < s → s ≤ T → ∀ y : ℝ, |chemFluxMLifted p (w s) y| ≤ CQ)
    (hL_bound : ∀ s, 0 < s → s ≤ T → ∀ y : ℝ, |logisticLifted p (w s) y| ≤ CL) :
    HasContinuousSlices T (fun t x => intervalConjugateDuhamelMapM p u₀ w t x) := by sorry
