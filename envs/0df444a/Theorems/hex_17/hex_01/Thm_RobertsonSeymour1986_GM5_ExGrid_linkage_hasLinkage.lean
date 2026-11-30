-- Prove2me | Theorems.hex_17.hex_01.Thm_RobertsonSeymour1986_GM5_ExGrid_linkage_hasLinkage
-- name    : RobertsonSeymour1986.GM5.ExGrid.linkage_hasLinkage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:27:41.938873+00:00
-- url     : https://prove2.me/theorems/170148c2-b135-54bc-9923-0210a05b3677
-- title:
--   A linkage through $C$ is a linkage inside $C\cup S\cup T$
-- statement:
--   Let $G$ be a graph, $C,S,T\subseteq V(G)$, and let $L$ be a list of pairwise vertex-disjoint $S$–$T$ paths whose inner vertices lie in $C$. Then $L$ is a family of $|L|$ disjoint $S$–$T$ paths all of whose vertices lie in $C\cup S\cup T$ (in the sense of the platform's Menger library).
--
--   This is the converse bookkeeping step to trimming, used to feed linkages into Menger's theorem.
--
--   **Formalization Note** Paths are duplicate-free vertex lists (`IsPathL`); an $S$–$T$ path through $C$ (`IsCPath`) has its first vertex in $S$, its last in $T$ and all other vertices in $C$; a linkage (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
-- source:
--   Standard; interface to Menger.menger_set.

import Mathlib
import Definitions.hex_47.hex_44.Def_Menger_Linkage
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem linkage_hasLinkage {V : Type} [DecidableEq V] (G : SimpleGraph V) (C S T : Finset V)
    (L : List (List V)) (h : IsLinkage G C S T L) :
    Menger.HasLinkage G (C ∪ S ∪ T) S T L.length := by sorry

end RobertsonSeymour1986.GM5.ExGrid
