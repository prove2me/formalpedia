-- Prove2me | Theorems.hex_0d.hex_ce.Thm_DirectedGlobalMincut_Sampling_binary_search_sampling
-- name    : DirectedGlobalMincut.Sampling.binary_search_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:17:24.658228+00:00
-- url     : https://prove2.me/theorems/0dcec532-2f0c-4fdc-be44-58943a3bbb27
-- title:
--   Footnote 1 end to end: the binary-search guess gives $\Pr[T_t$ 1-respects $S^*]>1/2$
-- statement:
--   Footnote 1 end to end: the binary-search guess supports the sampling procedure of Theorem 1.1.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative weights $w$. Let $\lambda\ge1$ be the minimum rooted cut weight, attained by some rooted cut. Let $T_0$ be a spanning $r$-arborescence and let $t$ satisfy $2^t\ge16n$. Then there is a grid index $j\ge0$ with the following properties, where $L=(5/4)^j$ and $q=w/L$.
--
--   1. $L$ is the threshold of the binary search: $w/(5/4)^j$ dominates a point of $\mathcal A_r$ and $w/(5/4)^{j+1}$ does not.
--   2. There is a marginal contraction kernel for $q$ (Lemma 2.2): it maps every arborescence $T$ to a random arborescence $T'$ with $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$.
--   3. After $t$ rounds of this kernel from $T_0$, the final arborescence $T_t$ satisfies
--   $$\Pr[T_t\ \text{1-respects}\ S^*]>\tfrac12\quad\text{for every rooted minimum cut } S^* .$$
--
--   So the guess found by binary search over the $(5/4)^j$ grid can replace Quanrud's approximation algorithm in the proof of Theorem 1.1, as footnote 1 states. The threshold satisfies $L\le\lambda<4L/3$, which gives $q(\delta^-(S^*))=\lambda/L<4/3$, the condition used in the proof.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, p. 3, footnote 1 (binary search instead of Quanrud's algorithm) combined with the proof of Theorem 1.1 (p. 3): with L the threshold of the geometric search, q = w/L, and t = ceil(log2(16n)) rounds of Lemma 2.2, the final tree 1-respects every rooted minimum cut with probability greater than 1/2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem binary_search_sampling {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∃ S, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, w e = lam)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ j : ℕ, Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ j) ∧
      ¬ Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ (j + 1)) ∧
      ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
        (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
        (∀ T, IsTree G r T → ∀ e, ∑ T', ((κ T) T').toReal * incidence T' e ≤
          (incidence T e + w e / (5 / 4 : ℝ) ^ j) / 2) ∧
        ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e = lam →
          1 / 2 < ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
            (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
