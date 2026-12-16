-- Prove2me | Theorems.hex_30.hex_92.Thm_Chemotaxis_Paper1_exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
-- name    : Chemotaxis.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:03.31153+00:00
-- url     : https://prove2.me/theorems/3092c41e-c27c-5216-9e5b-ef2c7cc9fd80
-- title:
--   Conditional half-Hölder regularity of the whole-line mild population trajectory
-- statement:
--   Let $m,\alpha,\gamma\ge1$ and $\chi\in\mathbb R$ be the mobility exponent, reaction exponent, signal production exponent, and sensitivity of the parabolic–elliptic chemotaxis system. Let $M,T\ge0$ be the population bound used for truncation and the final time. Let $u_0\in\mathrm{BUC}(\mathbb R)$ be the initial population, where $\mathrm{BUC}(\mathbb R)$ is the space of bounded uniformly continuous real functions on the whole line with the supremum norm $\|\cdot\|_\infty$.
--
--   The result is conditional on the contraction and population-strip hypotheses and on the auxiliary parameter restrictions below. Let $L_{\mathrm f}$ and $L_{\mathrm r}$ denote the designated Lipschitz bounds at level $M$ for the truncated chemotactic flux and the nonlinear part of the reaction, respectively. Require the supremum-distance contraction coefficient of the globally truncated mild map to satisfy $|\chi|\bigl(2L_{\mathrm f}/\sqrt{4\pi}\bigr)(2\sqrt T)+(1+L_{\mathrm r})T<1$, where $\pi$ is the circle constant. Let $u$ be the fixed-point trajectory of this mild map on $[0,T]$. Assume $0\le u(q,x)\le M$ for every $q\in[0,T]$ and $x\in\mathbb R$. Take real auxiliary parameters $\theta,\eta$ with $0<\theta<1$, $0<\eta<1$, and $\eta(1+\theta)<\theta$. Let $0<a\le b\le T$ define the observation window and let $\widetilde u$ denote the extension of $u$ to real times by the constant endpoint values outside $[0,T]$.
--
--   There exists $H\ge0$ such that for every $s,t\in[a,b]$ with $|t-s|\le1$,
--   $$
--   \|\widetilde u(t)-\widetilde u(s)\|_\infty\le H|t-s|^{1/2}.
--   $$
--
--   The estimate controls time increments of the mild population trajectory uniformly over the whole spatial line on the indicated positive-time window and for time separations at most one.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityBUCTimeHolder.lean, lines 155-315, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_93.hex_ca.Def_Chemotaxis_Paper1_WholeLineCauchyBUCFixedPoint
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
    (p : CMParams) {M T a b theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        |t - s| ≤ 1 →
        dist
          (wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t)
          (wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s) ≤
          H * |t - s| ^ (1 / 2 : ℝ) := by sorry
