-- Prove2me | Theorems.hex_23.hex_ab.Thm_Chemotaxis_Paper1_Lemma_2_2_direct
-- name    : Chemotaxis.Paper1.Lemma_2_2_direct
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:01.224593+00:00
-- url     : https://prove2.me/theorems/23abd1d2-5a12-59cf-bab7-87391ef5f21a
-- title:
--   Whole-line chemotactic potential and its first derivative
-- statement:
--   Let $u$ be a continuous real-valued function on $\mathbb{R}$ and assume that there exists a real constant $M$ such that $|u(y)|\le M$ for every $y\in\mathbb{R}$. Let $\lambda>0$ and $\mu>0$ be real parameters. Write $\sqrt{\lambda}$ for the positive square root of $\lambda$ and $S$ for the chemotactic potential associated with $u$, $\lambda$, and $\mu$. The variable $x$ denotes the point of evaluation, $y$ is the integration variable, $|\cdot|$ denotes absolute value, and $dy$ denotes integration with respect to Lebesgue measure. No boundary conditions are imposed on the whole-line domain.
--
--   1. For every $x\in\mathbb{R}$, the potential has the exponential kernel representation
--   $$
--   S(x)=\frac{\mu}{2\sqrt{\lambda}}\int_{\mathbb{R}} e^{-\sqrt{\lambda}|x-y|}u(y)\,dy.
--   $$
--
--   2. For every $x\in\mathbb{R}$, the first derivative $S'(x)$ with respect to $x$ is given by
--   $$
--   S'(x)=-\frac{\mu}{2}e^{-\sqrt{\lambda}x}\int_{(-\infty,x]}e^{\sqrt{\lambda}y}u(y)\,dy+\frac{\mu}{2}e^{\sqrt{\lambda}x}\int_{(x,\infty)}e^{-\sqrt{\lambda}y}u(y)\,dy.
--   $$
--
--   These identities express the potential and its spatial derivative directly in terms of $u$. The derivative formula separates the contribution from points at or to the left of $x$ from the contribution from points strictly to its right, with a negative prefactor for the former and a positive prefactor for the latter.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 2.2, PDF p. 12.
-- source:
--   Chemotaxis/Paper1/TravelingWaveEstimatesBase.lean, lines 1047-1056, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.Lemma_2_2_direct
    {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    (∀ x,
      Psi u l mu x =
        mu / (2 * Real.sqrt l) *
          ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * u y) ∧
    PsiDerivativeFormula u l mu := by sorry
