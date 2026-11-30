-- Prove2me | Theorems.hex_3b.hex_9e.Thm_DirectedGlobalMincut_Sampling_compressed_reach_iff
-- name    : DirectedGlobalMincut.Sampling.compressed_reach_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:04:23.12795+00:00
-- url     : https://prove2.me/theorems/3b9e1ea0-9a34-4282-9eb6-e38e4cbf40db
-- title:
--   In $H'_T$, $y_e$ reaches the sink $t_f$ iff $f\in P_T(e)$
-- statement:
--   In the compressed network, $y_e$ reaches exactly the sinks of its fundamental path.
--
--   Let $T$ be a spanning $r$-arborescence of $G$, and let $H'_T$ be the compressed auxiliary network of Section 4.4. It is built from one balanced segment tree per heavy-light piece. Its sinks $t_f$ are the segment-tree leaves: a leaf of the segment tree of a piece, at position $i$, is the sink of the $i$-th arc $f$ of that piece. For every arc $e$ of the index type and every such leaf $t_f$,
--
--   $$y_e \leadsto t_f \text{ in } H'_T \iff e\in E(G)\ \text{ and }\ f\in P_T(e),$$
--
--   where $\leadsto$ denotes reachability by a nonempty directed path.
--
--   The edge node $y_e$ is joined to the canonical segment-tree covers of $P_T(e)$ within each piece, and each segment node is joined to its two children. So $y_e$ reaches precisely the leaves below the cover nodes, which are the sinks of the arcs of $P_T(e)$. This is the property that makes $H'_T$ emulate $H_T$ (Lemma 4.3).
--
--   **Formalization Note** A segment node is a pair (piece key, (start, end, depth)), and it is a leaf when end = start + 1. Arcs not in $E(G)$ have no outgoing edges in $H'_T$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, proof of Lemma 4.3, p. 8: 'By construction of the auxiliary network, there is a path from a node y_e to sink t_f in H'_T if and only if f in P_T(e)', and p. 8 'each y_e can reach the same set of sinks t_f in H_T and H'_T'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
namespace DirectedGlobalMincut.Sampling

theorem compressed_reach_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (e : Fin m) (p : SegmentNode G r T) (hleaf : p.val.2.2.1 = p.val.2.1 + 1)
    (f : Fin m)
    (hf : ∃ hi : p.val.2.1 < (pieceEdges G r T p.val.1).length,
      (pieceEdges G r T p.val.1)[p.val.2.1] = f) :
    Relation.TransGen (compressedAdj G r T) (.inr (.inl e)) (.inr (.inr p)) ↔
      e ∈ G.arcs ∧ f ∈ pathEdges G T e := by sorry

end DirectedGlobalMincut.Sampling
