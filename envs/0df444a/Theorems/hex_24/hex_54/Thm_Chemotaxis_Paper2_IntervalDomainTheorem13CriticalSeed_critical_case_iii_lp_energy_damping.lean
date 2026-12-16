-- Prove2me | Theorems.hex_24.hex_54.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed_critical_case_iii_lp_energy_damping
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed.critical_case_iii_lp_energy_damping
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:46.399286+00:00
-- url     : https://prove2.me/theorems/2454b7af-964d-56d2-a240-44cf1ada42fa
-- title:
--   Conditional $L^P$ energy damping at $\alpha=m+\gamma-1$
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the cell density and chemical concentration of a classical solution on the unit interval. For every time $0<t<T$, assume $u(t,x)>0$ and $v(t,x)\ge0$ at every $x\in[0,1]$, including the endpoints. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote partial derivatives. Both functions satisfy homogeneous Neumann conditions $u_x=v_x=0$ at $x=0,1$ for every $0<t<T$.
--
--   The dimension parameter $N$ is a positive integer, with no additional restriction on it in this estimate on the fixed interval. The flux power $m$, logistic damping exponent $\alpha$, chemical production exponent $\gamma$, chemical decay rate $\mu$, and chemical production coefficient $\nu$ are strictly positive. The growth rate $a$ and logistic damping coefficient $b$ are nonnegative. This conditional estimate requires a positive chemotactic strength $\chi_0$, a nonnegative sensitivity exponent $\beta$, the critical relation $\alpha=m+\gamma-1$, and a real energy exponent $P>1$. It also requires $F_P<b$, where $F_P=\chi_0(P-1)(\nu+S_\beta H_P)/(P-1+m)$, $S_\beta$ is the sensitivity factor at exponent $\beta$, and $H_P$ is the critical profile factor for the model parameters at exponent $P$.
--
--   Write $E_P(t)=\int_0^1|u(t,x)|^P\,dx$ for the energy. Let $D_P$ be the power absorption remainder for the powers $P$ and $P+\alpha$, with lower-power coefficient $a+1$ and higher-power coefficient $b-F_P$. The conclusions are
--
--   1. The time-independent remainder satisfies $D_P\ge0$.
--   2. For every $0<t<T$, the ordinary time derivative of $E_P$ satisfies
--
--   $$
--   \frac{1}{P}\frac{dE_P}{dt}(t)+E_P(t)\le D_P.
--   $$
--
--   The estimate supplies an autonomous differential inequality for the $P$-th density moment. The strict coefficient gap $b-F_P$ is the amount of logistic damping used in the power absorption remainder.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalSeed.lean, lines 266-439, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_15.hex_15.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction

theorem Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed.critical_case_iii_lp_energy_damping
    {p : CM2Params} {T P : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1) (hP : 1 < P)
    (hcoef : criticalCaseIIICoefficient p P < p.b) :
    0 ≤ criticalCaseIIIDampingConstant p P ∧
      ∀ t, 0 < t → t < T →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ criticalCaseIIIDampingConstant p P := by sorry
