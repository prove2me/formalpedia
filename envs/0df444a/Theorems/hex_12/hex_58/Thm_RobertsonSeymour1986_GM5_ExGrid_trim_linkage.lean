-- Prove2me | Theorems.hex_12.hex_58.Thm_RobertsonSeymour1986_GM5_ExGrid_trim_linkage
-- name    : RobertsonSeymour1986.GM5.ExGrid.trim_linkage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:27:41.884941+00:00
-- url     : https://prove2.me/theorems/1258d4a8-da6e-5627-8292-68185d4dc280
-- title:
--   Trimming a linkage to one with inner vertices in $C$
-- statement:
--   Let $G$ be a graph and $C,S,T\subseteq V(G)$. If $G$ contains $k$ pairwise vertex-disjoint $S$–$T$ paths all of whose vertices lie in $C\cup S\cup T$, then $G$ contains $k$ pairwise vertex-disjoint $S$–$T$ paths whose inner vertices all lie in $C$.
--
--   Each path is replaced by the subpath from its last vertex in $S$ to the first vertex in $T$ after it. This converts the output of Menger's theorem into linkages through $C$.
--
--   **Formalization Note** Paths are duplicate-free vertex lists (`IsPathL`); an $S$–$T$ path through $C$ (`IsCPath`) has its first vertex in $S$, its last in $T$ and all other vertices in $C$; a linkage (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Section 3 (paths without inner vertices in A); standard.

import Mathlib
import Definitions.hex_47.hex_44.Def_Menger_Linkage
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem trim_linkage {V : Type} [DecidableEq V] (G : SimpleGraph V) (C S T : Finset V) (k : ℕ)
    (h : Menger.HasLinkage G (C ∪ S ∪ T) S T k) :
    ∃ L : List (List V), L.length = k ∧ IsLinkage G C S T L := by sorry

end RobertsonSeymour1986.GM5.ExGrid
