-- Prove2me | Theorems.hex_20.hex_58.Thm_DirectedGlobalMincut_Sampling_in_weight_split
-- name    : DirectedGlobalMincut.Sampling.in_weight_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:15.233796+00:00
-- url     : https://prove2.me/theorems/2058d3fc-7aa6-5912-aeb2-ec9f6a980e82
-- title:
--   $h(V\times S)=h(\delta^-(S))+h(S\times S)$, hence $h(\delta^-(S))\ge1$
-- statement:
--   Splitting the weight entering a vertex set.
--
--   Let $G$ be a directed graph, let $h$ be a real weight on its arcs, and let $S$ be a set of vertices. Write $h(V\times S)$ for the total weight of arcs with head in $S$, $h(S\times S)$ for the weight of arcs with both ends in $S$, and $h(\delta^-(S))$ for the weight of arcs entering $S$ from outside. Then
--
--   $$h(V\times S)=h(\delta^-(S))+h(S\times S).$$
--
--   Consequently, if $h(V\times S)\ge|S|$ and $h(S\times S)\le|S|-1$, then $h(\delta^-(S))\ge1$.
--
--   This is the final counting step in the proof of Claim 4.1. There $h$ is the projection of the demand flow, $h(V\times S)=|S|$ comes from the unit in-degree demands, and $h(S\times S)\le|T[S]|=|S|-1$ comes from routing inside the subtree $T[S]$ when $T$ $1$-respects $S$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2, proof of Claim 4.1, p. 6: 'h(delta^-(S)) = h(V x S) - h(S x S) >= |S| - (|S| - 1) = 1'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem in_weight_split {n m : ℕ} (G : Graph n m) (h : Fin m → ℝ) (S : Finset (Fin n)) :
    ∑ a ∈ G.arcs.filter (fun a => G.head a ∈ S), h a =
      ∑ a ∈ G.enteringArcs S, h a + ∑ a ∈ G.arcs.filter (fun a => G.tail a ∈ S ∧ G.head a ∈ S), h a ∧
    (((S.card : ℝ) ≤ ∑ a ∈ G.arcs.filter (fun a => G.head a ∈ S), h a) →
      ∑ a ∈ G.arcs.filter (fun a => G.tail a ∈ S ∧ G.head a ∈ S), h a ≤ (S.card : ℝ) - 1 →
      1 ≤ ∑ a ∈ G.enteringArcs S, h a) := by sorry

end DirectedGlobalMincut.Sampling
