-- Prove2me | Theorems.hex_34.hex_e8.Thm_DirectedGlobalMincut_Sampling_algorithm_1_sparse
-- name    : DirectedGlobalMincut.Sampling.algorithm_1_sparse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:13:15.137445+00:00
-- url     : https://prove2.me/theorems/34e899ac-1a54-5d74-81de-40328ded8a61
-- title:
--   Algorithm 1 with an output law on at most $2(m+1)$ arborescences
-- statement:
--   Algorithm 1 has an output law with at most $2(m+1)$ outcomes.
--
--   Let $G=(V,E)$ be a digraph with $m$ arcs and root $r$, let $T$ be a spanning $r$-arborescence, and let $h\in\mathbb R^E_{\ge0}$ satisfy Lemma 3.1 (b)–(c):
--   $$h(E)=n-1,\qquad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every rooted cut } S .$$
--   Then there are $k\le2(m+1)$ spanning $r$-arborescences $T'_1,\dots,T'_k$ and probabilities $p_1,\dots,p_k>0$ with $\sum_ip_i=1$ such that
--   $$\sum_{i=1}^kp_i\,\mathbf 1_{T'_i}=\frac{\mathbf 1_T+h}{2}.$$
--
--   This is the output law of Algorithm 1 when the integral flow $f$ of Lemma 3.1 is drawn from a Carathéodory decomposition of $h$ into at most $m+1$ swap structures (`cut_polytope_caratheodory`). Each swap structure $R$ splits $T+R$ into two arborescences (`two_arborescence_decomposition`), and the algorithm returns one of the two with probability $1/2$. So one round of marginal contraction needs only polynomially many outcomes.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Algorithm 1 and E[1_{T'}] = (1_T + E[f])/2 (p. 4), with Lemma 3.1 (b)-(c) (p. 3): the output law of Algorithm 1 can be chosen with support of size at most 2(m+1); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem algorithm_1_sparse {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (T' : Fin k → Finset (Fin m)), k ≤ 2 * (m + 1) ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsTree G r (T' i)) ∧
      ∀ e, ∑ i, p i * incidence (T' i) e = (incidence T e + h e) / 2 := by sorry

end DirectedGlobalMincut.Sampling
