-- Prove2me | Theorems.hex_3f.hex_9b.Thm_FoundationsRL_E2DStructured_finite_convex_alternative
-- name    : FoundationsRL.E2DStructured.finite_convex_alternative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:23:33.100328+00:00
-- url     : https://prove2.me/theorems/3f9b0a91-de48-43f3-8253-2faece63e246
-- title:
--   Finite convex alternative without topology (minimax over a finite simplex)
-- statement:
--   Let $\iota$ be a finite index set and $X$ a nonempty set equipped with a mixing operation $(t,x,y)\mapsto x\oplus_t y$. Let $\varphi_i:X\to\mathbb R$, $i\in\iota$, be convex along mixtures:
--   $$\varphi_i(x\oplus_t y)\le t\,\varphi_i(x)+(1-t)\,\varphi_i(y)\qquad(0\le t\le1).$$
--   Let $c\in\mathbb R$ and suppose that for every probability vector $\nu$ on $\iota$ ($\nu_i\ge0$, $\sum_i\nu_i=1$) there is $x\in X$ with $\sum_i\nu_i\varphi_i(x)<c$. Then there is a single $x\in X$ with
--   $$\varphi_i(x)<c\quad\text{for every }i\in\iota.$$
--
--   This is the minimax theorem $\inf_{x}\max_{\nu}\sum_i\nu_i\varphi_i(x)=\max_\nu\inf_x\sum_i\nu_i\varphi_i(x)$ in the case where the maximizing player has finitely many pure strategies, so that its mixed strategies form a compact simplex; the minimizing player's set needs no topology. It is the instance of Lemma 41 used for Proposition 24 when $\mathcal F$ is finite: there $X=\Delta(\Pi)$ with the mixture of measures, and $\varphi_f(p)$ is the DEC objective at $f$.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, Appendix A.3, Lemma 41 (Sion's minimax theorem), p. 191, special case where one player has finitely many pure strategies; used in Exercise 10, p. 80

import Mathlib

namespace FoundationsRL.E2DStructured

theorem finite_convex_alternative {ι X : Type*} [Fintype ι] [Nonempty X]
    (mix : ℝ → X → X → X) (φ : ι → X → ℝ)
    (hφ : ∀ i x y (t : ℝ), 0 ≤ t → t ≤ 1 → φ i (mix t x y) ≤ t * φ i x + (1 - t) * φ i y)
    (c : ℝ) (h : ∀ ν : ι → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 → ∃ x, ∑ i, ν i * φ i x < c) :
    ∃ x, ∀ i, φ i x < c := by sorry

end FoundationsRL.E2DStructured
