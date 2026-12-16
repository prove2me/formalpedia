-- Prove2me | Theorems.hex_39.hex_49.Thm_Chemotaxis_Paper3_intervalDomainM_entropyTimeTerm_eq_lp_split
-- name    : Chemotaxis.Paper3.intervalDomainM_entropyTimeTerm_eq_lp_split
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:48.472337+00:00
-- url     : https://prove2.me/theorems/39491744-6af2-5e2f-ba2a-888d5736b1cf
-- title:
--   Decomposition of the entropy time term into two weighted time terms
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a classical solution on $[0,1]$ up to a time $T>0$. For every $s\in(0,T)$ and $x\in[0,1]$, assume $u(s,x)>0$ and $v(s,x)\ge 0$. On the interior $(0,1)$ the equations are $u_s=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints. Subscripts denote partial derivatives in time $s$ or space $x$. Here $m>0$ is the density exponent in the chemotactic flux, $\chi_0\in\mathbb R$ is the chemotactic coefficient, and $\beta\ge 0$ is the signal attenuation exponent. The coefficients $a,b\ge 0$ govern growth and logistic damping, $\alpha>0$ is the logistic exponent, $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent.
--
--   For a real weight exponent $q$, define $W_q(t,x)=|u(t,x)|^{q-2}u(t,x)\partial_t u(t,x)$, where $|\cdot|$ is absolute value. For any positive reference density $u_*$ and every time $t\in(0,T)$,
--   $$
--   \int_0^1 \left[1-\left(\frac{u_*}{u(t,x)}\right)^{2m-1}\right]\partial_t u(t,x)\,dx
--   =\int_0^1 W_1(t,x)\,dx-u_*^{2m-1}\int_0^1 W_{2-2m}(t,x)\,dx.
--   $$
--   All integrals are with respect to the spatial variable $x$.
--
--   The identity rewrites the entropy time term exactly as the difference of weighted time terms of orders $1$ and $2-2m$, with the latter multiplied by $u_*^{2m-1}$. The reference density need not satisfy an equilibrium relation.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropySlopeIdentity.lean, lines 115-235, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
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
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Analysis.SpecificLimits.Basic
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

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem Chemotaxis.Paper3.intervalDomainM_entropyTimeTerm_eq_lp_split
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (huStar : 0 < uStar) :
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) =
      intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm 1 u t) -
        uStar ^ (2 * p.m - 1) * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm (2 - 2 * p.m) u t) := by sorry
