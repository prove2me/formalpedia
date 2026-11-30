-- Prove2me | Theorems.hex_32.hex_8f.Thm_RobertsonSeymour1986_GM5_ExGrid_demands
-- name    : RobertsonSeymour1986.GM5.ExGrid.demands
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:04.117603+00:00
-- url     : https://prove2.me/theorems/328ffbc6-dd82-5bf5-a10b-12ea70da6c42
-- title:
--   Routing many demands disjointly without a grid minor
-- statement:
--   Let $r\ge2$ and suppose $G$ has no $r\times r$ grid minor. Let $C\subseteq V(G)$ and let $(S_l,T_l)$, $l<M$, be pairs of vertex sets. If for every $l$ there are at least $K(r,M)=(2MD_r^2c_r+1)^M$ disjoint $S_l$–$T_l$ paths with inner vertices in $C$, then there are paths $P_0,\dots,P_{M-1}$, pairwise vertex-disjoint, with $P_l$ an $S_l$–$T_l$ path with inner vertices in $C$.
--
--   This is Theorem 9 of Diestel–Jensen–Gorbunov–Thomassen in the form used to build a clique minor.
--
--   **Formalization Note** Paths are duplicate-free vertex lists (`IsPathL`); an $S$–$T$ path through $C$ (`IsCPath`) has its first vertex in $S$, its last in $T$ and all other vertices in $C$; a linkage (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Theorem 9.

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem demands (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ¬ IsMinor (grid r) G) (M : ℕ) (C : Finset V) (S T : Fin M → Finset V)
    (F : Fin M → List (List V)) (hF : ∀ l, IsLinkage G C (S l) (T l) (F l))
    (hlen : ∀ l, Kdem r M ≤ (F l).length) :
    ∃ p : Fin M → List V, (∀ l, IsCPath G C (S l) (T l) (p l)) ∧
      ∀ l l', l ≠ l' → ∀ v ∈ p l, v ∉ p l' := by sorry

end RobertsonSeymour1986.GM5.ExGrid
