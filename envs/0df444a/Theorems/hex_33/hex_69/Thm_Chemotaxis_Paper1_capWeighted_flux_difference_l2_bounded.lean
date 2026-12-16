-- Prove2me | Theorems.hex_33.hex_69.Thm_Chemotaxis_Paper1_capWeighted_flux_difference_l2_bounded
-- name    : Chemotaxis.Paper1.capWeighted_flux_difference_l2_bounded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:57:55.795728+00:00
-- url     : https://prove2.me/theorems/33693ffc-38f9-58b1-85be-055021b1335b
-- title:
--   Cap-weighted square-integral bound for the chemotactic flux difference
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the chemotaxis parameters, with mobility exponent $m\ge 1$, logistic exponent $\alpha\ge 1$, elliptic source exponent $\gamma\ge 1$ and chemotactic coefficient $\chi\in\mathbb R$. Let $M\ge 0$, $0\le\eta<1$ and $R\in\mathbb R$. For the spatial variable $x\in\mathbb R$, set $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$, where $\eta$ is the exponential rate and $R$ is the cap parameter. Let $u_1,u_2$ be bounded continuous real functions on $\mathbb R$ with $0\le u_i(x)\le M$ for every $x$ and each $i\in\{1,2\}$. Assume $w|u_2-u_1|^2$ is Lebesgue integrable. For each $i$, let $V_i$ be the bounded whole-line solution of $V_i-V_i''=u_i^\gamma$, with primes denoting spatial derivatives. The weighted flux difference is $g=\sqrt w\,(u_2^m V_2'-u_1^m V_1')$.
--
--   1. The function $g^2$ is Lebesgue integrable on $\mathbb R$.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}|g(x)|^2\,dx\le 2\left[\left(\frac{M^m\gamma M^{\gamma-1}}{1-\eta}\right)^2+\left(mM^{m-1}M^\gamma\right)^2\right]\int_{\mathbb R}w(x)|u_2(x)-u_1(x)|^2\,dx.
--   $$
--   A power with exponent zero is taken to be $1$, including when $M=0$.
--
--   This estimate controls the square-integral of the weighted nonlinear flux difference by the weighted population difference with a constant independent of $R$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityNonlinearity.lean, lines 61-261, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c5.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNonlinearity
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.capWeighted_flux_difference_l2_bounded
    (p : CMParams) {M eta R : ℝ}
    (hM : 0 ≤ M) (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
        capWeightedFluxDifference p eta R u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ,
          capWeightedFluxDifference p eta R u₂ u₁ x ^ 2) ≤
        capWeightedFluxSquareConstant p M eta *
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by sorry
