-- Prove2me | Theorems.hex_27.hex_75.Thm_DirectedGlobalMincut_Sampling_real_weight_tree_sampling
-- name    : DirectedGlobalMincut.Sampling.real_weight_tree_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:57:18.641776+00:00
-- url     : https://prove2.me/theorems/2775d21d-33d5-5525-8fdc-78fb78e64624
-- title:
--   Real weights: a tree distribution with $\mathbb E[\mathbf 1_U]\le w/L$ and $\Pr[1\text{-resp } S]\ge 2-w(\delta^{in}(S))/L$
-- statement:
--   Tree sampling for real-weighted graphs.
--
--   Let $G$ be a directed graph with root $r$ and nonnegative **real** arc weights $w$. Suppose every rooted cut has weight at least $\lambda>0$, and let $0<L\le\lambda$. Then there is a finite probability distribution $(c_i,U_i)$ on spanning $r$-arborescences such that:
--
--   1. its marginals are dominated by $q=w/L$: $\ \mathbb E[\mathbf 1_U(e)]\le w_e/L$ for every arc $e$;
--   2. for every rooted cut $S$ (nonempty, $r\notin S$), a sampled tree $U$ $1$-respects $S$ with probability
--   $$\Pr\big[\,|U\cap\delta^{\mathrm{in}}(S)|=1\,\big]\ \ge\ 2-\frac{w(\delta^{\mathrm{in}}(S))}{L}.$$
--
--   This is the sampling guarantee of the proof of Theorem 1.1 in existential form. With $q=w/L$ and $L\le\lambda<\frac43L$, a rooted minimum cut $S^*$ has $w(\delta^{\mathrm{in}}(S^*))/L=\lambda/L<4/3$. So $S^*$ is $1$-respected with probability greater than $2/3$, for arbitrary real weights.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: q(e) = w_e/L with L <= lambda, Edmonds' point x <= w/lambda <= q, and 'Since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]'; existence version for real weights; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem real_weight_tree_sampling {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧ (∀ e, ∑ i, c i * incidence (U i) e ≤ w e / L) ∧
      ∀ S, IsRootedCut r S →
        2 - (∑ e ∈ G.enteringArcs S, w e) / L ≤
          ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
