-- Prove2me | Theorems.hex_1c.hex_31.Thm_DirectedGlobalMincut_Sampling_real_weight_sampling_whp
-- name    : DirectedGlobalMincut.Sampling.real_weight_sampling_whp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:10.901137+00:00
-- url     : https://prove2.me/theorems/1c31c017-b0cf-5f8e-8171-eeede210d7ba
-- title:
--   Real weights: $c\lceil\log_2 n\rceil$ sampled trees miss a near-minimum rooted cut w.p. $\le n^{-c}$
-- statement:
--   High-probability tree sampling for real-weighted graphs.
--
--   Let $G$ be a directed graph on $n$ vertices with root $r$ and nonnegative real arc weights $w$. Suppose every rooted cut has weight at least $\lambda>0$, and let $0<L\le\lambda$ and $c\in\mathbb N$. Then there is a finite probability distribution on spanning $r$-arborescences with the following property. Draw $R=c\lceil\log_2n\rceil$ independent trees from it. Then, for every rooted cut $S$ with
--   $$w(\delta^{\mathrm{in}}(S))<\tfrac43L,$$
--   the probability that none of them $1$-respects $S$ is at most $n^{-c}$.
--
--   With $L\le\lambda<\frac43L$, the rooted minimum cuts satisfy the hypothesis. This is the high-probability guarantee of the sampling stage of Theorem 1.1, in existential form, for arbitrary real weights.
--
--   **Formalization Note** The $R$-fold product law is a sum over index sequences weighted by products of the single-sample probabilities; $\lceil\log_2n\rceil$ is `Nat.clog 2 n`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Repeat the above independently O(log n) times ... With high probability, one tree 1-respects S*'; real-weight existential form with c * ceil(log2 n) samples and failure probability n^{-c}; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem real_weight_sampling_whp {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) (c : ℕ) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e < 4 / 3 * L →
        ∑ σ : Fin (c * Nat.clog 2 n) → Fin k, (∏ i, p (σ i)) *
          (if ∀ i, ¬ OneRespects G (U (σ i)) S then 1 else 0) ≤ 1 / (n : ℝ) ^ c := by sorry

end DirectedGlobalMincut.Sampling
