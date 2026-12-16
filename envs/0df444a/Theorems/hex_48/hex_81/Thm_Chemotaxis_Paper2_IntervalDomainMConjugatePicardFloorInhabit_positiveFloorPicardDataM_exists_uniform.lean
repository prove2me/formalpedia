-- Prove2me | Theorems.hex_48.hex_81.Thm_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit_positiveFloorPicardDataM_exists_uniform
-- name    : Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit.positiveFloorPicardDataM_exists_uniform
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:29.015803+00:00
-- url     : https://prove2.me/theorems/48815370-d878-535d-bbd6-148f3da7d611
-- title:
--   Conditional uniform Picard estimates under a positive initial floor
-- statement:
--   Fix a real initial size bound $B$ and a real initial floor $\ell>0$. Use real model parameters $a,b\ge0$, $\alpha,m,\gamma,\mu,\nu>0$, $\beta\ge0$, and $\chi_0\in\mathbb R$. Here $a,b,\alpha$ define the logistic reaction $r(a-br^\alpha)$ for density $r$, $m,\beta$ are the density and sensitivity exponents in the flux, $\mu,\nu,\gamma$ are the chemical decay coefficient, production coefficient, and production exponent, and $\chi_0$ is the chemotactic coefficient. The positive integer parameter $N$ does not enter the interval operators. Given a real initial profile $u_0$ on $[0,1]$, let $U$ denote its homogeneous Neumann heat evolution. Let $\Phi$ be the Duhamel map obtained by adding to $U$ the logistic reaction integral against the Neumann heat operator and the flux integral against the spatially differentiated Dirichlet heat operator with coefficient $-\chi_0$. At a density slice $f$ the flux is $f^m v_f'/(1+v_f)^\beta$, with chemical response determined by $-v_f''+\mu v_f=\nu f^\gamma$ and zero endpoint derivatives. Primes are spatial derivatives.
--
--   There exists a real $T>0$, chosen before $u_0$, such that the following conclusions hold conditionally for every continuous $u_0$ with $|u_0(x)|\le B$ and $\ell\le u_0(x)$ for every $x\in[0,1]$. For each such profile there exist real constants $M,c,K,C_0$ satisfying
--   $$
--   M>0,\qquad c>0,\qquad 0\le K<1,\qquad C_0\ge0.
--   $$
--   All pointwise trajectory bounds below are for every time $0<t\le T$ and every $x\in[0,1]$. A trajectory $w$ meets the size and floor bounds if $|w(t,x)|\le M$ and $c\le w(t,x)$ throughout that range. Spatial continuity means continuity of each slice with $0<t\le T$. Joint measurability means measurability of the spatial zero extension on $\mathbb R\times\mathbb R$.
--
--   1. The homogeneous trajectory $U$ meets the size and floor bounds, has continuous spatial slices, and is jointly measurable.
--   2. For every trajectory $w$ meeting the size and floor bounds and having continuous spatial slices, $\Phi(w)$ meets the same bounds. If $w$ is also jointly measurable, $\Phi(w)$ has continuous spatial slices. Joint measurability is preserved for every jointly measurable input, without the other hypotheses in this item.
--   3. For every pair of trajectories $u,w$ meeting the bounds, having continuous spatial slices, and being jointly measurable, and every real $d$ with $|u(t,x)-w(t,x)|\le d$ throughout the stated range,
--   $$
--   |\Phi(u)(t,x)-\Phi(w)(t,x)|\le Kd.
--   $$
--   4. The first iterate differs from the homogeneous trajectory by at most $C_0$, so $|\Phi(U)(t,x)-U(t,x)|\le C_0$ throughout the stated range.
--
--   The result supplies invariant bounds, regularity preservation, a strict contraction factor, and an initial discrepancy bound on a common time interval. The time horizon is uniform over the specified initial profiles, while the conclusion does not require the other constants to be uniform over those profiles.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugatePicardFloorInhabit.lean, lines 83-402, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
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
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.PDE.PositiveFloorPicard
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalFullSemigroupOperator_Linfty_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM IntervalConjugateMildSolutionM
  chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice)
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_joint_measurable_prime
  intervalDomainLift_measurable_of_continuous_prime logisticLifted_joint_measurable_prime)
open Chemotaxis.IntervalDuhamelIntegrability (intervalFullSemigroupOperator_continuous_of_bounded)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit.positiveFloorPicardDataM_exists_uniform
    (p : CM2Params) (Braw floor : ℝ) (hfloor_pos : 0 < floor) :
    ∃ T : ℝ, 0 < T ∧
      ∀ u₀ : intervalDomainPoint → ℝ,
        Continuous u₀ →
        (∀ x, |u₀ x| ≤ Braw) →
        (∀ x, floor ≤ u₀ x) →
        ∃ D : PositiveFloorPicardData (conjugateMBase u₀) (conjugateMPhi p u₀),
          D.T = T := by sorry
