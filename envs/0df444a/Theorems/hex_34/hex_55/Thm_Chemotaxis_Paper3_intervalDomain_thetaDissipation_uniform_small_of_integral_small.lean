-- Prove2me | Theorems.hex_34.hex_55.Thm_Chemotaxis_Paper3_intervalDomain_thetaDissipation_uniform_small_of_integral_small
-- name    : Chemotaxis.Paper3.intervalDomain_thetaDissipation_uniform_small_of_integral_small
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:08:57.776361+00:00
-- url     : https://prove2.me/theorems/34555332-1b89-5fce-a149-47c5dc076851
-- title:
--   Uniform closeness to a constant from a small dissipation moment for bounded Lipschitz nonnegative functions on the unit interval
-- statement:
--   Let $u_*>0$, $\theta>0$, $K\ge0$, $G\ge0$ and $\varepsilon>0$ be real numbers. Then there exists $q>0$, depending only on $u_*,\theta,K,G,\varepsilon$, such that the following holds for every continuous function $f:[0,1]\to\mathbb R$ satisfying
--
--   1. $f(x)\ge0$ for all $x\in[0,1]$,
--
--   2. $|f(x)|\le K$ for all $x\in[0,1]$,
--
--   3. $|f(x)-f(y)|\le G\,|x-y|$ for all $x,y\in[0,1]$,
--
--   4. the dissipation moment is small, namely
--   $$
--   \int_0^1\big(f(x)-u_*\big)\big(f(x)^{\theta}-u_*^{\theta}\big)\,dx<q .
--   $$
--
--   Then
--   $$
--   |f(x)-u_*|<\varepsilon\qquad\text{for every }x\in[0,1].
--   $$
--
--   The result is a quantitative compactness statement. On the class of nonnegative functions on $[0,1]$ bounded by $K$ and Lipschitz with constant $G$, smallness of the integral moment $\int_0^1(f-u_*)(f^\theta-u_*^\theta)\,dx$ forces uniform closeness of $f$ to the constant $u_*$, with a threshold $q$ that is uniform over the whole class.
-- source:
--   Chemotaxis/Paper3/IntervalDomainThetaMomentUniform.lean, lines 62-175, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_56.hex_60.Def_Chemotaxis_Paper3_IntervalDomainThetaMomentUniform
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
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [local instance] Chemotaxis.Paper3.intervalDomainThetaMomentMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomain_thetaDissipation_uniform_small_of_integral_small
    {uStar theta K G eps : ℝ}
    (huStar : 0 < uStar) (htheta : 0 < theta)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (heps : 0 < eps) :
    ∃ q > 0, ∀ f : C(intervalDomainPoint, ℝ),
      (∀ x, 0 ≤ f x) →
      (∀ x, |f x| ≤ K) →
      LipschitzWith ⟨G, hG⟩ f →
      intervalDomain.integral
          (fun x => intervalDomainThetaDissipationIntegrand uStar theta (f x)) < q →
      ∀ x, |f x - uStar| < eps := by sorry
