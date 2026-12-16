-- Prove2me | Theorems.hex_20.hex_25.Thm_Chemotaxis_Paper1_lemma_2_5
-- name    : Chemotaxis.Paper1.lemma_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:16.382108+00:00
-- url     : https://prove2.me/theorems/20252def-3e3c-550a-80ce-1d3284ada020
-- title:
--   Conditional weighted $L^p$ estimate for the chemotactic potential gradient on the real line
-- statement:
--   Fix an exponent $p>1$, a source exponent $\gamma>0$, a decay coefficient $\lambda>0$, and a production coefficient $\mu>0$. There exist a threshold $\kappa_*>0$ and a constant $C>0$ such that the following conditional result holds for every $0\leq\kappa<\kappa_*$.
--
--   Let $u$ be a nonnegative, continuous, bounded density on $\mathbb R$. Let $w$ be a strictly positive, twice continuously differentiable weight on $\mathbb R$ with exponential decay, meaning that $w(x)\leq e^{-a|x|}$ for some $a>0$ and every $x\in\mathbb R$. The class of weights requires $|w'(x)|\leq b w(x)$ and $|w''(x)|\leq d w(x)$ for some $b,d>0$ and every $x\in\mathbb R$. In addition, assume the common bound $|w'(x)|\leq\kappa w(x)$ and $|w''(x)|\leq\kappa w(x)$ for every $x\in\mathbb R$, where primes denote spatial derivatives. Assume that $u^{\gamma p}w$ is Lebesgue integrable on $\mathbb R$.
--
--   For each evaluation point $x\in\mathbb R$, define the potential $v$ by the whole-line convolution
--   $$
--   v(x)=\frac{\mu}{2\sqrt{\lambda}}\int_{\mathbb R}e^{-\sqrt{\lambda}|x-y|}u(y)^\gamma\,dy.
--   $$
--   Here $y$ is the integration variable and $dy$ denotes Lebesgue measure. No boundary conditions are imposed.
--
--   1. The function $|v'|^p w$ is Lebesgue integrable on $\mathbb R$.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}|v'(x)|^p w(x)\,dx\leq C\int_{\mathbb R}u(x)^{\gamma p}w(x)\,dx.
--   $$
--   Both integrals use Lebesgue measure $dx$.
--
--   This result transfers weighted $L^p$ integrability from the source $u^\gamma$ to the spatial gradient of its potential, with a bound uniform over the admissible densities and weights and over all $\kappa$ below the chosen threshold.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 2.5, PDF p. 13.
-- source:
--   Chemotaxis/Paper1/Lemma25Estimates.lean, lines 771-835, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.lemma_2_5 : Lemma_2_5 := by sorry
