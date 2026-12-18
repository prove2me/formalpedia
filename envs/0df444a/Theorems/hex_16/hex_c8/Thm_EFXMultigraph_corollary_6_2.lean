-- Prove2me | Theorems.hex_16.hex_c8.Thm_EFXMultigraph_corollary_6_2
-- name    : EFXMultigraph.corollary_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:02:31.175084+00:00
-- url     : https://prove2.me/theorems/16c8736c-9941-5f2b-84dd-8ff6574f52e9
-- title:
--   Corollary 6.2 — every allocation in main case A admits a complete EFX allocation
-- statement:
--   Corollary 6.2 (arXiv:2606.18665v1, p. 17). Given an allocation in main case A, we can construct a complete EFX allocation.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
-- source:
--   arXiv:2606.18665v1, Corollary 6.2, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Corollary 6.2 (arXiv:2606.18665v1, p. 17). Given an allocation in main case A, we can construct
a complete EFX allocation. -/
theorem corollary_6_2 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseA U X) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by sorry

end EFXMultigraph
