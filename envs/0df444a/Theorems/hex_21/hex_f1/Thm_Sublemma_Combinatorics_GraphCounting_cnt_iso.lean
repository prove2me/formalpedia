-- Prove2me | Theorems.hex_21.hex_f1.Thm_Sublemma_Combinatorics_GraphCounting_cnt_iso
-- name    : Sublemma.Combinatorics.GraphCounting.cnt_iso
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T05:26:18.42971+00:00
-- url     : https://prove2.me/theorems/21f137e2-8db0-5cfd-a235-dcb0f1aa3622
-- title:
--   Graph-homomorphism count is isomorphism invariant
-- statement:
--   Relabelling vertices via a graph isomorphism $\varphi : G \simeq_g H$ preserves the weighted homomorphism sum:
--
--   $$\text{cnt}(G, R, w) = \text{cnt}(H, R, w).$$
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/GraphCounting.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_82.hex_c0.Def_Sublemma_GraphCounting_cnt

namespace Sublemma.Combinatorics.GraphCounting
lemma cnt_iso {V W C A : Type*} [Fintype V] [Fintype W] [Fintype C] [CommSemiring A]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (R : C → C → Prop)
    (w : C → A) : cnt G R w = cnt H R w := by sorry
end Sublemma.Combinatorics.GraphCounting
