-- Prove2me | Theorems.hex_06.hex_d2.Thm_Chemotaxis_Paper2_IntervalDomainMRestartedLpLinfGeneral_restartFluxM_lq_root_le_of_lp
-- name    : Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.restartFluxM_lq_root_le_of_lp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:59:59.905978+00:00
-- url     : https://prove2.me/theorems/06d271d1-48d3-5295-8334-d209457f6e26
-- title:
--   Conditional $L^Q$ bound for the restarted chemotactic flux
-- statement:
--   Let $u$ and $v$ be the cell density and chemical concentration of a classical solution on the closed unit interval $[0,1]$ up to time $T>0$. For every $0<t<T$, assume $u(t,x)>0$ and $v(t,x)\ge 0$ on $[0,1]$. In the interior the equations are $u_t=u_{xx}-\chi_0\partial_x(u^m v_x/(1+v)^\beta)+u(A-Bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both spatial derivatives vanish at $x=0$ and $x=1$. Subscripts denote partial derivatives. Here $m>0$ is the flux exponent, $\beta\ge 0$ is the sensitivity exponent, $\chi_0$ is the real chemotactic coefficient, $A,B\ge 0$ are the logistic growth and damping coefficients, $\alpha>0$ is the logistic exponent, $\mu>0$ is the chemical decay rate, $\nu>0$ is the chemical production coefficient, and $\gamma>0$ is the production exponent.
--
--   Let $a>0$ be the restart time and $h\ge 0$ the window length, with $a+h<T$. Fix real exponents $Q>1$ and $P=mQ$ with $\gamma\le P$. The estimate is conditional on a real bound $C$ satisfying $\int_0^1 u(\tau,z)^P\,dz\le C$ for every time $0<\tau<T$, where $z$ is the spatial integration variable. For any elapsed time $s\in[0,h]$, let $F_s(y)$ denote the restarted flux $u(a+s,y)^m v_x(a+s,y)/(1+v(a+s,y))^\beta$ at the spatial point $y$. Then
--
--   $$
--   \left(\int_0^1 |F_s(y)|^Q\,dy\right)^{1/Q}\le 2\nu(C+1)(C+1)^{1/Q}.
--   $$
--
--   The estimate converts a time-uniform density moment bound into a spatial $L^Q$ bound for the nonlinear chemotactic flux at each time in the restart window. The spatial integrals use Lebesgue measure.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMRestartedLpLinfGeneral.lean, lines 25-160, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_24.hex_4d.Def_Chemotaxis_Paper2_IntervalDomainMRestartSources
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
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel

theorem Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.restartFluxM_lq_root_le_of_lp
    {p : CM2Params} {T a h s P Q C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hQ : 1 < Q) (hmQ : p.m * Q = P) (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hs : s ∈ Icc (0 : ℝ) h) :
    (∫ y, ‖restartFluxM p a h u v s y‖ ^ Q ∂ intervalMeasure 1) ^ (1 / Q) ≤
      (2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q) := by sorry
