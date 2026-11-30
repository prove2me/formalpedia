-- Prove2me | Theorems.hex_23.hex_ab.Thm_TeschlODE_LocalBehavior_HG_conjugacy_contraction
-- name    : TeschlODE.LocalBehavior.HG.conjugacy_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T09:20:42.243123+00:00
-- url     : https://prove2.me/theorems/23ab7b63-8720-53f0-acfd-ed6e504dc3bd
-- title:
--   Conjugacy equation $(\mathrm{id}+h)\circ(T+g_2) = (T+g_1)\circ(\mathrm{id}+h)$ has a unique bounded continuous solution
-- statement:
--   Let $E$ be a real Banach space and $T$ a bounded linear operator on $E$ with bounded inverse $T^{-1}$. Let $P$ be a bounded projection ($P^2=P$, $\|Pv\|\le p\|v\|$) commuting with $T$, and suppose that for some $\theta \ge 0$
--
--   $$
--   \|TPv\| \le \theta\|v\|, \qquad \|T^{-1}(v-Pv)\| \le \theta\|v\| \qquad (v\in E).
--   $$
--
--   Let $g_1, g_2:E\to E$ be maps with $\|g_1(x)-g_1(y)\|\le\varepsilon\|x-y\|$, $\|g_1\|\le M_1$, $g_2$ continuous with $\|g_2\|\le M_2$, and suppose $F_2 = T + g_2$ is a bijection with continuous inverse. If
--
--   $$
--   \kappa := 2\theta + \varepsilon(p+\theta) < 1,
--   $$
--
--   then there is a unique bounded continuous $h:E\to E$ such that
--
--   $$
--   (\mathrm{id}+h)\circ(T+g_2) = (T+g_1)\circ(\mathrm{id}+h),
--   $$
--
--   and it satisfies $\sup_x\|h(x)\| \le (p+\theta)(M_1+M_2)/(1-\kappa)$.
--
--   With $g_2 = 0$ this is the existence and uniqueness part of Teschl's Lemma 9.7 (the conjugacy $\varphi = \mathrm{id}+h$ with $\varphi\circ A = f\circ\varphi$, $f = A+g$); with $g_1 = 0$ it produces the inverse conjugacy, and the uniqueness statement for $g_1=g_2$ is the mechanism behind Corollary 9.8. The hyperbolic splitting enters only through the two operator bounds, so no adapted norm is needed once $T$ is a sufficiently long time-$\tau$ map of a hyperbolic linear flow.
--
--   **Formalization Note** Uniqueness is among bounded continuous functions (`BoundedContinuousFunction E E`); the inverse of $F_2$ is passed as a continuous map `F2inv` with the two inverse identities.
-- source:
--   Teschl, Ordinary Differential Equations and Dynamical Systems (author's preliminary version of AMS GSM 140, 2012), p. 262, Lemma 9.7 and its proof (contraction argument on bounded continuous functions); generalized here to two perturbations $g_1, g_2$ as used for the inverse conjugacy and for Corollary 9.8, and to a splitting with $\|TP\|, \|T^{-1}(1-P)\| \le \theta$ in the given norm

import Mathlib

namespace TeschlODE.LocalBehavior.HG

theorem conjugacy_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
(T Tinv P : E →L[ℝ] E)
    (hTTi : ∀ v, T (Tinv v) = v) (hTiT : ∀ v, Tinv (T v) = v)
    (hPP : ∀ v, P (P v) = P v) (hPT : ∀ v, P (T v) = T (P v))
    (θ p ε M1 M2 : ℝ) (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hTP : ∀ v, ‖T (P v)‖ ≤ θ * ‖v‖) (hTQ : ∀ v, ‖Tinv (v - P v)‖ ≤ θ * ‖v‖)
    (hPn : ∀ v, ‖P v‖ ≤ p * ‖v‖)
    (g1 g2 F2inv : E → E)
    (hg1 : ∀ x y, ‖g1 x - g1 y‖ ≤ ε * ‖x - y‖) (hg1b : ∀ x, ‖g1 x‖ ≤ M1)
    (hg2 : Continuous g2) (hg2b : ∀ x, ‖g2 x‖ ≤ M2)
    (hF2i : Continuous F2inv) (hF2a : ∀ x, F2inv (T x + g2 x) = x)
    (hF2b : ∀ y, T (F2inv y) + g2 (F2inv y) = y)
    (hsmall : 2 * θ + ε * (p + θ) < 1) :
    ∃ h : BoundedContinuousFunction E E, (∀ x, (T x + g2 x) + h (T x + g2 x) = T (x + h x) + g1 (x + h x)) ∧
      (∀ x, ‖h x‖ ≤ (p + θ) * (M1 + M2) / (1 - (2 * θ + ε * (p + θ)))) ∧
      ∀ h' : BoundedContinuousFunction E E, (∀ x, (T x + g2 x) + h' (T x + g2 x) = T (x + h' x) + g1 (x + h' x)) →
        h' = h := by sorry

end TeschlODE.LocalBehavior.HG
