-- Prove2me | Theorems.hex_05.hex_f3.Thm_Chemotaxis_Paper2_IntervalDomainLpBootstrapEnergyInequality_intervalDomain_LpBootstrapEnergyInequality_of_regularity
-- name    : Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality.intervalDomain_LpBootstrapEnergyInequality_of_regularity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.061371+00:00
-- url     : https://prove2.me/theorems/05f3e18a-1d2a-575f-872d-3b5f0e8837ea
-- title:
--   Conditional power energy inequality from tested chemotactic cross diffusion
-- statement:
--   Fix a positive integer parameter $N$ and real model parameters $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$, and $\chi_0$ of unrestricted sign. Let $T>0$ be the real time horizon, $t$ the time variable, and $x$ the position on $[0,1]$. Assume $u$, the population density, and $v$, the chemical concentration, form a classical solution with $u>0$ and $v\ge0$ on the closed spatial interval for $0<t<T$. Their equations on $(0,T)\times(0,1)$ are
--   $$
--   u_t=u_{xx}-\chi_0\partial_x\bigl(u(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha),\qquad 0=v_{xx}-\mu v+\nu u^\gamma.
--   $$
--   Subscripts denote partial derivatives. Both outward normal derivatives vanish at the endpoints for $0<t<T$. The parameters $a$ and $b$ govern population growth and damping, $\alpha$ is the logistic exponent, $\mu$ and $\nu$ govern chemical removal and production, $\gamma$ is the production exponent, and $\beta$ and $\chi_0$ control chemotactic sensitivity and strength. The model parameter $m$ does not enter this linear-in-$u$ flux specialization. The integer $N$ enters the starting-exponent threshold.
--
--   For a real exponent $q$, write $M_q(t)=\int_0^1 u(t,x)^q\,dx$, with $dx$ denoting spatial integration. Assume that the real exponent increment $\rho$ is positive, that the real starting exponent $p_0$ satisfies $p_0>\max\{1,\rho N/2\}$, and that $M_{p_0}$ has a real upper bound independent of $t$ for $0<t<T$. The conditional result also assumes the following cross-diffusion estimate. For every real $\varepsilon>0$ and then every real $q>1$, there exists a real constant $C_{\varepsilon,q}$ such that
--   $$
--   \mathcal E_q(t)\le\varepsilon\int_0^1 u(t,x)^{q-2}|u_x(t,x)|^2\,dx+C_{\varepsilon,q}M_{q+\rho}(t)\qquad (0<t<T).
--   $$
--   Here $\mathcal E_q(t)$ denotes the tested chemotactic cross-diffusion energy term at time $t$ and exponent $q$, and $\varepsilon$ is the coefficient of the weighted gradient integral. Then for every real $q\ge p_0$ there exist real constants $A,B,K>0$ and $L$, all independent of time, such that
--   $$
--   \frac{1}{q}M_q'(t)+A\int_0^1\left|\partial_x\bigl(u(t,x)^{q/2}\bigr)\right|^2\,dx+B M_q(t)\le K M_{q+\rho}(t)+L\qquad (0<t<T).
--   $$
--   The prime denotes the time derivative.
--
--   The result supplies the differential energy inequality for the spatial power bootstrap from a tested cross-diffusion bound and control at the starting exponent.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLpBootstrapEnergyInequality.lean, lines 372-560, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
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
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality.intervalDomain_LpBootstrapEnergyInequality_of_regularity
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hcross : CrossDiffusionBootstrapEstimate intervalDomain params T rho u v)
    (hboot :
      AbstractLpBootstrapHypothesis intervalDomain u (params.N : ℝ) T rho p0) :
    LpBootstrapEnergyInequality intervalDomain u T rho p0 := by sorry
