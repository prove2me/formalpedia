-- Prove2me | Theorems.hex_12.hex_9b.Thm_DirectedGlobalMincut_Sampling_cut_polytope_extreme_points
-- name    : DirectedGlobalMincut.Sampling.cut_polytope_extreme_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:07:21.676547+00:00
-- url     : https://prove2.me/theorems/129b6581-c52a-54a7-99cf-9cdb9c0adc76
-- title:
--   The vertices of the Lemma 3.1 polytope $P_T$ are exactly its $0/1$ points (swap structures)
-- statement:
--   The vertices of the Lemma 3.1 polytope are exactly its $0/1$ points.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and let $T$ be a spanning $r$-arborescence. Put
--   $$P_T=\Bigl\{h\in\mathbb R^E:\ h\ge0,\quad h(E)=n-1,\quad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every nonempty } S\subseteq V\setminus\{r\}\Bigr\}.$$
--   Then
--   $$\operatorname{ext}P_T=\{\mathbf 1_R:\ R\subseteq E,\ \mathbf 1_R\in P_T\}.$$
--
--   By `swap_structure_iff_integral_point`, the right-hand side is the set of indicator vectors of the swap structures of $T$, i.e. the edge sets $R$ such that $T+R$ splits into two arborescences as in Claim 4.2 and Figure 3. This sharpens `cut_polytope_integral`, which shows only that every vertex is a $0/1$ vector: conversely, every $0/1$ point of $P_T$ is a vertex, because $P_T\subseteq[0,1]^E$ (`cut_polytope_indegree`).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (b)-(c) (p. 3) and Section 4.3, Claim 4.2 and Figure 3 (p. 7): the vertices of the polytope of fractional solutions of Lemma 3.1 (b)-(c) are exactly its 0/1 points, i.e. the swap structures of T; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical

namespace DirectedGlobalMincut.Sampling

theorem cut_polytope_extreme_points {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) :
    let P : Set (Fin m → ℝ) := {h | (∀ e, 0 ≤ h e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S}
    P.extremePoints ℝ = {x | x ∈ P ∧ ∃ R : Finset (Fin m), x = incidence R} := by sorry

end DirectedGlobalMincut.Sampling
