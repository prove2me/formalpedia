-- Prove2me | Theorems.hex_17.hex_35.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_lemma31_above_capacity_M
-- name    : Chemotaxis.Paper2.IntervalDomainMChiNonpos.lemma31_above_capacity_M
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.055012+00:00
-- url     : https://prove2.me/theorems/17359de5-f94d-54e1-844f-a755eba52dc2
-- title:
--   Conditional supremum norm monotonicity before an above-capacity observation
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution on $[0,1]$. For every $0<t<T$, the density is positive and the concentration is nonnegative throughout $[0,1]$. On $(0,1)$ they satisfy
--   $$
--   \partial_t u=\partial_{xx}u-\chi_0\partial_x\!\left(\frac{u^m\partial_x v}{(1+v)^\beta}\right)+u(a-bu^\alpha),\qquad 0=\partial_{xx}v-\mu v+\nu u^\gamma,
--   $$
--   with $\partial_xu=\partial_xv=0$ at both endpoints for $0<t<T$. Here $x$ is the spatial coordinate, $m>0$ is the flux exponent, $\beta\ge0$ is the sensitivity exponent, $\mu,\nu>0$ are the chemical decay and production coefficients, $\gamma>0$ is the production exponent, and $\alpha>0$ is the logistic exponent. The parameter set also allows a positive integer $N$, which does not enter the interval equations. Assume that the real chemotactic coefficient satisfies $\chi_0\le0$ and that the real growth and damping coefficients satisfy $a>0$ and $b>0$. The conclusion is conditional on an observation time $0<t_0<T$ satisfying $\|u(t_0,\cdot)\|_\infty>(a/b)^{1/\alpha}$, where the norm is the supremum of the absolute value over $[0,1]$ and $(a/b)^{1/\alpha}$ is the logistic carrying capacity. Then for every $t_1$ and every $t_2$ with $0<t_1\le t_0$, $0<t_2\le t_0$, and $t_1\le t_2$,
--   $$
--   \|u(t_2,\cdot)\|_\infty\le\|u(t_1,\cdot)\|_\infty.
--   $$
--
--   The strict inequality at the observation time yields nonincrease throughout the preceding positive-time interval, including the observation time itself. The result makes no monotonicity assertion after $t_0$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMChiNonposLemma31.lean, lines 158-391, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Set
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainMChiNonpos.lemma31_above_capacity_M
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {T : ℝ} (_hT : 0 < T) {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t₀ : ℝ} (_ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    (hsup : (p.a / p.b) ^ (1 / p.α) < intervalDomainM.supNorm (u t₀)) :
    SupNormNonincreasingOn intervalDomainM u (Set.Ioc (0 : ℝ) t₀) := by sorry
