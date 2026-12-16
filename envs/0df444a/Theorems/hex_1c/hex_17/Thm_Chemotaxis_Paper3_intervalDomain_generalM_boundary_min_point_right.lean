-- Prove2me | Theorems.hex_1c.hex_17.Thm_Chemotaxis_Paper3_intervalDomain_generalM_boundary_min_point_right
-- name    : Chemotaxis.Paper3.intervalDomain_generalM_boundary_min_point_right
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:11:00.976844+00:00
-- url     : https://prove2.me/theorems/1c1737ec-2b10-5889-aec1-59b8c183d41b
-- title:
--   Conditional lower bound for the time derivative at a right-endpoint minimum
-- statement:
--   Let $T>0$ and let $u$ and $v$ be real-valued functions of real time and position $x\in[0,1]$, representing the population density and chemical concentration, respectively. The parameter set includes a positive integer $N$ that does not enter the equations on the unit interval. The real parameters $m,\alpha,\gamma,\mu,\nu$ are positive and $a,b$ are nonnegative. Here $m$ is the population exponent in the chemotactic flux, $\alpha$ is the logistic damping exponent, $\gamma$ is the chemical production exponent, $\mu$ and $\nu$ are the chemical decay and production coefficients, and $a$ and $b$ are the logistic growth and damping coefficients. The chemotactic strength $\chi_0$ and sensitivity exponent $\beta$ satisfy $\chi_0\ge 0$ and $\beta\ge 1$.
--
--   Assume that for every time $s\in(0,T)$ the spatial profiles of both functions are twice continuously differentiable on $(0,1)$ and satisfy $u(s,x)>0$ and $v(s,x)\ge 0$ for every $x\in[0,1]$. For each fixed $x\in[0,1]$, both time profiles are continuously differentiable on $(0,T)$, and their time-derivative fields are jointly continuous on $(0,T)\times(0,1)$. At every $s\in(0,T)$ and $x\in(0,1)$, the equations are $\partial_s u=\partial_{xx}u-\chi_0\partial_x\bigl(u^m\partial_x v/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. The operators $\partial_s$, $\partial_x$, and $\partial_{xx}$ denote the time derivative and the first and second spatial derivatives, respectively. For every $s\in(0,T)$, both functions satisfy homogeneous Neumann conditions at $0$ and $1$, meaning that their one-sided spatial derivatives from within the interval vanish at both endpoints.
--
--   The estimate is conditional on the right endpoint attaining a spatial minimum relative to the interior at the time in question. Fix any $t\in(0,T)$ and suppose that $u(t,1)\le u(t,y)$ for every $y\in(0,1)$. Set $z=u(t,1)$ and define $\Theta(q)=q^q(1+q)^{-(1+q)}$ for $q\ge 0$, with $0^0=1$. Then
--   $$
--   a z-bz^{1+\alpha}-\chi_0\mu\,\Theta(\beta-1)z^m
--   \le \left.\frac{d}{ds}u(s,1)\right|_{s=t}.
--   $$
--
--   The estimate bounds the instantaneous time derivative of the density at the fixed right endpoint from below by the logistic reaction evaluated at the endpoint density minus the scalar chemotactic loss term. It applies at times satisfying the stated minimum condition.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMBoundary.lean, lines 265-394, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_53.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomain_generalM_boundary_min_point_right
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmin : ∀ y ∈ Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) 1 ≤ intervalDomainLift (u t) y) :
    generalMLogisticRhs p (intervalDomainLift (u t) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 1) t := by sorry
