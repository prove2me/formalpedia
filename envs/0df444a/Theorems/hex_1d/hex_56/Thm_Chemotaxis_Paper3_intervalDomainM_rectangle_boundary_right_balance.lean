-- Prove2me | Theorems.hex_1d.hex_56.Thm_Chemotaxis_Paper3_intervalDomainM_rectangle_boundary_right_balance
-- name    : Chemotaxis.Paper3.intervalDomainM_rectangle_boundary_right_balance
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:10:50.717879+00:00
-- url     : https://prove2.me/theorems/1d56962c-9aa1-55a4-b16b-18281b1020a8
-- title:
--   Conditional temporal bounds at right-endpoint extrema
-- statement:
--   Let $T>0$, and let the population density $u$ and chemical concentration $v$ be a classical solution on $[0,1]$ with $u>0$ and $v\ge 0$ throughout the closed spatial interval for every positive time less than $T$. In the interior the equations are
--   $$
--   u_t=u_{yy}-\chi_0\partial_y\bigl(u^m(1+v)^{-\beta}v_y\bigr)+u(a-bu^\alpha),\qquad 0=v_{yy}-\mu v+\nu u^\gamma.
--   $$
--   Subscripts denote partial derivatives in time or in the spatial coordinate $y$. Both first spatial derivatives vanish at $y=0$ and $y=1$ for all times in $(0,T)$. The real parameters $a,b\ge 0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent, $m>0$ is the density exponent in the chemotactic flux, $\beta\ge 0$ is the sensitivity exponent, $\chi_0$ is the chemotactic coefficient with no sign restriction, $\mu>0$ is the chemical decay rate, $\nu>0$ is the chemical production coefficient, and $\gamma>0$ is the production exponent. The parameter data also include a positive integer $N$, which does not enter the interval equations.
--
--   Fix $t\in(0,T)$ and write $U=u(t,1)$ and $V=v(t,1)$ for the density and concentration at the right endpoint. Define the reaction and chemotaxis contribution there by
--   $$
--   F=U(a-bU^\alpha)-\chi_0U^m(1+V)^{-\beta}(\mu V-\nu U^\gamma).
--   $$
--   The bounds on the time derivative at the fixed endpoint are conditional on the corresponding spatial comparisons.
--
--   1. If $u(t,y)\le U$ for every $y\in(0,1)$, then
--   $$
--   u_t(t,1)\le F.
--   $$
--
--   2. If $U\le u(t,y)$ for every $y\in(0,1)$, then
--   $$
--   F\le u_t(t,1).
--   $$
--
--   These inequalities provide the upper temporal bound when the right endpoint attains the spatial maximum and the lower temporal bound when it attains the spatial minimum.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMRectangleBoundarySlopes.lean, lines 200-344, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Complex.RealDeriv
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
open Set Filter Topology
open Chemotaxis.IntervalDomain Chemotaxis.PDE Chemotaxis.Paper2
open Chemotaxis

theorem Chemotaxis.Paper3.intervalDomainM_rectangle_boundary_right_balance
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ((∀ y ∈ Ioo (0 : ℝ) 1,
        intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 1) →
      deriv (fun r => intervalDomainLift (u r) 1) t ≤
        intervalDomainLift (u t) 1 *
            (p.a - p.b * (intervalDomainLift (u t) 1) ^ p.α) -
          p.χ₀ * (intervalDomainLift (u t) 1) ^ p.m *
            ((1 + intervalDomainLift (v t) 1) ^ (-p.β) *
              (p.μ * intervalDomainLift (v t) 1 -
                p.ν * (intervalDomainLift (u t) 1) ^ p.γ))) ∧
    ((∀ y ∈ Ioo (0 : ℝ) 1,
        intervalDomainLift (u t) 1 ≤ intervalDomainLift (u t) y) →
      intervalDomainLift (u t) 1 *
            (p.a - p.b * (intervalDomainLift (u t) 1) ^ p.α) -
          p.χ₀ * (intervalDomainLift (u t) 1) ^ p.m *
            ((1 + intervalDomainLift (v t) 1) ^ (-p.β) *
              (p.μ * intervalDomainLift (v t) 1 -
                p.ν * (intervalDomainLift (u t) 1) ^ p.γ)) ≤
        deriv (fun r => intervalDomainLift (u r) 1) t) := by sorry
