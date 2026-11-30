-- Prove2me | Theorems.hex_1f.hex_27.Thm_CoverTime537_SpecifiedStart_cover_tail_geometric
-- name    : CoverTime537.SpecifiedStart.cover_tail_geometric
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:16:51.928855+00:00
-- url     : https://prove2.me/theorems/1f27110a-f304-4aa4-bdbd-a1a4459a8eeb
-- title:
--   Geometric decay of cover tails under uniform covering paths
-- statement:
--   Let $P$ be a stochastic matrix on a finite state space $V$ (nonnegative entries, rows summing to one). Suppose there are a length bound $L\in\mathbb N$ and a weight $q>0$ such that from every state $x$ there is a trajectory $x=\omega_0,\omega_1,\dots,\omega_\ell$ with $\ell\le L$ that visits every state of $V$ and has probability $\prod_{i<\ell}P(\omega_i,\omega_{i+1})\ge q$. Then for every start $x$ and every $t\in\mathbb N$,
--
--   $$\mathbb P_x(\tau_{\mathrm{cov}}>t)\le (1-q)^{\lfloor t/(L+1)\rfloor},$$
--
--   the cover-tail sequence $t\mapsto\mathbb P_x(\tau_{\mathrm{cov}}>t)$ is summable, and
--
--   $$\mathbb E_x\,\tau_{\mathrm{cov}}=\sum_{t\ge0}\mathbb P_x(\tau_{\mathrm{cov}}>t)\le \frac{L+1}{q}.$$
--
--   Here $\tau_{\mathrm{cov}}$ is the first time all states have been visited, counting the start at time $0$.
--
--   This is the standard restart argument: every block of $L+1$ steps contains, with probability at least $q$, a full covering excursion. It gives finiteness of expected cover times (and of related series dominated by the cover tail) and a crude explicit upper bound on expected cover times, for instance on graphs with a universal vertex.
--
--   **Formalization Note** The tail probabilities are the finite cylinder sums `MarkovMixing.coverTailProb`, and the expectation is the tail-sum `MarkovMixing.expCoverTime`.
-- source:
--   Standard restart argument; used for the finite-expectation convention of Aghazadeh, How Hard Is It to Compute Cover Time?, STOC 2027 submission #537, §1 p.2 and §3 p.7 ("All expectations here are finite because the graph is finite and connected"), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/537.pdf

import Definitions.hex_8c.hex_8c.Def_CoverTime537_SpecifiedStart_Walk

namespace CoverTime537.SpecifiedStart
/-- Uniform geometric decay of the cover tail of a finite stochastic matrix. -/
theorem cover_tail_geometric {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : MarkovMixing.IsStochastic P) (L : ℕ) (q : ℝ) (hq : 0 < q)
    (hcov : ∀ x, ∃ ℓ ≤ L, ∃ ω : Fin (ℓ+1) → V, ω 0 = x ∧ (∀ y, ∃ i, ω i = y) ∧
      q ≤ MarkovMixing.pathWeight P ω) (x : V) :
    (∀ t, MarkovMixing.coverTailProb P x t ≤ (1 - q) ^ (t / (L+1))) ∧
    Summable (MarkovMixing.coverTailProb P x) ∧
    MarkovMixing.expCoverTime P x ≤ (L+1) / q := by sorry
end CoverTime537.SpecifiedStart
