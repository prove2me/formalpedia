-- Prove2me | Theorems.hex_21.hex_dc.Thm_EFXMultigraph_lemma_G_6
-- name    : EFXMultigraph.lemma_G_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:07.693492+00:00
-- url     : https://prove2.me/theorems/21dc0dbf-71a0-57d8-a27e-e920f7d8b8d0
-- title:
--   Lemma G.6 — main case F yields a complete EFX allocation or an allocation with FP1–FP8
-- statement:
--   Lemma G.6 (arXiv:2606.18665v1, p. 61). If an allocation is in main case F, we can construct an allocation that is either a complete EFX allocation or satisfies all properties FP1–FP8.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
-- source:
--   arXiv:2606.18665v1, Lemma G.6, p. 61 (PDF 61)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.6 (arXiv:2606.18665v1, p. 61). If an allocation is in main case F, we can construct an
allocation that is either a complete EFX allocation or satisfies all properties FP1–FP8. -/
theorem lemma_G_6 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseF U X) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y ∨
      ∃ k u v : Fin n, FP1to5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧ FP8 U Y k := by sorry

end EFXMultigraph
