-- Prove2me | Theorems.hex_0c.hex_a3.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap_intervalDomainM_agmon_absorbed_of_lp_bound
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.intervalDomainM_agmon_absorbed_of_lp_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:04.891975+00:00
-- url     : https://prove2.me/theorems/0ca3d1a7-9c7a-5374-b6f7-a0722f5ac929
-- title:
--   Conditional Agmon absorption of a higher density moment on the Neumann unit interval
-- statement:
--   Let $(u,v)$ be a classical solution on $I=[0,1]$ for times $0<t<T$, where $T>0$ is the solution horizon, $u$ is the population density, and $v$ is the chemical concentration. Assume $u>0$ and $v\ge0$ on the closed interval and homogeneous Neumann conditions for both at $x=0,1$. In the interior, $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote time or spatial derivatives. The model index $N$ is a positive integer. The flux exponent is $m>0$, the logistic growth and damping coefficients are $a,b\ge0$, the damping exponent is $\alpha>0$, and the signal production exponent is $\gamma>0$. The signal decay and production coefficients are $\mu,\nu>0$, the chemotactic sensitivity is $\chi_0\in\mathbb R$, and the sensitivity decay exponent is $\beta\ge0$.
--
--   The estimate is conditional on a real seed exponent $p_0>0$, a real testing exponent $P\ge p_0$, and a real increment $0<\rho<2p_0$. Assume that a real constant $C_0$ bounds the seed moment $\int_0^1u(t,x)^{p_0}\,dx\le C_0$ for every $0<t<T$. For each absorption coefficient $\varepsilon>0$ and every $0<t<T$,
--
--   $$
--   \int_0^1u(t,x)^{P+\rho}\,dx
--   \le \varepsilon\frac{P^2}{4}\int_0^1u(t,x)^{P-2}|u_x(t,x)|^2\,dx + M B^A.
--   $$
--
--   Here $x$ is the spatial coordinate, $u_x$ is the spatial derivative, $M=\max\{C_0,0\}$, $A=(P+\rho-p_0)/P$, $\vartheta=(P-p_0)/P$, and $\eta=(\vartheta+A)/2$. The base of the remainder is $B=\max\{1,(4c+1)^{1/(1-\eta)}\}$ with $c=2M+2\sqrt{M(M/\varepsilon)}$.
--
--   The seed moment bound permits control of the higher moment by an arbitrarily small multiple of the weighted gradient dissipation and an explicit remainder independent of time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalBootstrap.lean, lines 94-230, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality

theorem Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.intervalDomainM_agmon_absorbed_of_lp_bound
    {p : CM2Params} {T rho p0 P C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hrho : 0 < rho) (hp0 : 0 < p0) (hP : p0 ≤ P)
    (hrho2 : rho < 2 * p0)
    (hseed : ∀ t, 0 < t → t < T →
      intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0) :
    ∀ eps > 0, ∀ t, 0 < t → t < T →
      intervalDomain.integral (fun x => (u t x) ^ (P + rho)) ≤
        eps * ((P ^ 2 / 4) *
          intervalDomainLpWeightedGradientDissipation P u t) +
            scalarSeedAgmonAbsorbConstant (max C0 0) P p0 rho eps := by sorry
