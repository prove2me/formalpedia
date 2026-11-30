-- Prove2me | Theorems.hex_2b.hex_0a.Thm_DirectedGlobalMincut_Sampling_tree_arcs_count_identity
-- name    : DirectedGlobalMincut.Sampling.tree_arcs_count_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:36:17.311143+00:00
-- url     : https://prove2.me/theorems/2b0a7046-21ef-5f2f-a47d-a358c64627da
-- title:
--   $|T\cap\delta^-(S)|+|T\cap E(S)|=|S|$ for arborescences and $r\notin S$
-- statement:
--   Tree arcs entering a set plus tree arcs inside it equal its size.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $S\subseteq V\setminus\{r\}$. Then
--   $$|T\cap\delta^-(S)|+|T\cap E(S)|=|S|,$$
--   where $E(S)$ is the set of arcs with both endpoints in $S$.
--
--   Every vertex $v\ne r$ has exactly one entering arc in $T$. For $v\in S$, that arc either enters $S$ from outside or lies inside $S$. Consequences:
--
--   1. the crossing number satisfies $|T\cap\delta^-(S)|\le|S|$ (`tree_crossing_le_card`);
--   2. $T$ 1-respects $S$ if and only if $T$ has exactly $|S|-1$ arcs inside $S$, as in `one_respected_inside`;
--   3. for the crossing count $X=|T\cap\delta^-(S)|$ in the proof of Theorem 1.1, $X-1=|S|-1-|T\cap E(S)|$ counts the arcs that $T$ is missing from a spanning arborescence of $S$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (spanning r-arborescences and the crossing number |T ∩ delta^-(S)|, p. 2); each non-root vertex has exactly one entering tree arc, giving an exact count of tree arcs entering and inside a rooted set; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem tree_arcs_count_identity {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hr : r ∉ S) :
    (T ∩ G.enteringArcs S).card +
      (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card = S.card := by sorry

end DirectedGlobalMincut.Sampling
