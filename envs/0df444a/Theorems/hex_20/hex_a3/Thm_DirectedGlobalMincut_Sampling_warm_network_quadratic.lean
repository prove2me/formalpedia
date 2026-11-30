-- Prove2me | Theorems.hex_20.hex_a3.Thm_DirectedGlobalMincut_Sampling_warm_network_quadratic
-- name    : DirectedGlobalMincut.Sampling.warm_network_quadratic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:51:35.557687+00:00
-- url     : https://prove2.me/theorems/20a3e171-91c2-59dc-b68f-b6736576f363
-- title:
--   $H_T$ can be quadratic: a family with $mn\le4|E(H_T)|$
-- statement:
--   The warm-up network $H_T$ can have $\Omega(mn)$ arcs.
--
--   For every $k\ge0$ there is a directed graph $G$ on $n=k+1$ vertices with $m=2k$ arcs, and a spanning $0$-arborescence $T$ of $G$, such that the warm-up flow network $H_T$ of Section 4.1 (with any capacities $q$) satisfies
--   $$m\,n\ \le\ 4\,|E(H_T)| .$$
--
--   The construction is a directed path $0\to1\to\cdots\to k$, which is the arborescence $T$, plus one back arc $(j+1)\to0$ for each $j<k$. The tree path of the back arc from $j+1$ consists of the $j+1$ tree arcs $0\to1,\dots,j\to j+1$, so the auxiliary arcs alone number $\sum_{j<k}(j+1)=k(k+1)/2$.
--
--   Together with the upper bound $|E(H_T)|\le mn$ (`warm_network_size`), this shows that the uncompressed network has $\Theta(mn)$ arcs in the worst case. This is what the source means by "too large to be used efficiently", and why the auxiliary arcs are replaced by heavy-light decompositions and segment trees with $O(\log^2n)$ arcs per edge.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4, p. 4-5: 'a simple flow network H_T which has all the desired properties, except it is too large to be used efficiently'; explicit family where H_T has at least mn/4 arcs (n = k+1 vertices, m = 2k arcs: a directed path tree plus one back arc to the root from every vertex); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem warm_network_quadratic (k : ℕ) (q : Fin (2 * k) → ℝ) :
    ∃ (G : Graph (k + 1) (2 * k)) (T : Finset (Fin (2 * k))),
      IsTree G 0 T ∧ (2 * k) * (k + 1) ≤ 4 * (warmNetwork G 0 T q).graph.arcs.card := by sorry

end DirectedGlobalMincut.Sampling
