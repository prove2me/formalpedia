-- Prove2me | Theorems.hex_25.hex_af.Thm_ReputationExit_gainMixed_mean
-- name    : ReputationExit.gainMixed_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:55:56.289933+00:00
-- url     : https://prove2.me/theorems/25afcf68-edd6-57f5-a62b-5472602ec496
-- title:
--   A mixed punishment acts through its mean: $N(\gamma)$ is the Nash set at cost $\mathbb E_\gamma[c]$
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3. Let the regime randomize its punishment according to a lottery $\gamma$ on a bounded set $C\subseteq\mathbb R$ of punishments, and write $\bar c_\gamma=\sum_{c\in C}\gamma(c)\,c$ for the expected punishment. Recall that a dissident with signal $x$ who faces the others' attack profile $\pi$ and the cost $c$ of a failed attack has interim gain from attacking
--
--   $$
--   U(c,\pi,x)=\mathbb E\bigl[(1+c)\mathbf 1\{\theta<A_\pi(\theta)\}-c\ \big|\ x\bigr].
--   $$
--
--   Then:
--
--   1. The gain against the lottery equals the gain at the expected punishment: for every attack profile $\pi$ and signal $x$,
--   $$
--   \sum_{c\in C}\gamma(c)\,U(c,\pi,x)=U(\bar c_\gamma,\pi,x).
--   $$
--   2. Consequently the dissidents' Nash correspondence at $\gamma$ coincides with the Nash set of the game whose cost of failure is $\bar c_\gamma$: $N(\gamma)$ consists of the profiles that attack wherever $U(\bar c_\gamma,\pi,x)>0$ and abstain wherever $U(\bar c_\gamma,\pi,x)<0$.
--
--   The dissidents' payoff ($a_i$ if the regime falls, $-a_ic$ if it survives; p. 20 of the source) is affine in $c$. So a mixed long-run action matters to the short-run players only through its mean. This is what lets the proof of Theorem 2 (p. 37) compare the critical state $\theta^*(\sigma^*(h^t))$ at a mixed action with the critical states at pure actions.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, p. 20 (dissident payoffs u_i = a_i if θ < A, −a_i c if θ ≥ A) and Proof of Theorem 2(2), p. 37 (θ*(σ*(h^t)) at mixed actions)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter

theorem gainMixed_mean (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (hC : ∃ K, ∀ c ∈ C, |c| ≤ K) (γ : PMF C) :
    (∀ (π : AttackProfile) (x : ℝ),
      G.gainMixed ς γ π.1 x = G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x) ∧
    G.nash ς γ = {π | ∀ x,
      (0 < G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x → π.1 x = 1) ∧
      (G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x < 0 → π.1 x = 0)} := by sorry
