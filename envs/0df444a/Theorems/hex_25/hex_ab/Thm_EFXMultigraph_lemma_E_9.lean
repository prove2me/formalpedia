-- Prove2me | Theorems.hex_25.hex_ab.Thm_EFXMultigraph_lemma_E_9
-- name    : EFXMultigraph.lemma_E_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:28.472232+00:00
-- url     : https://prove2.me/theorems/25ab93e6-7e7a-5c16-b037-d1bb8a216090
-- title:
--   Lemma E.9 — main case D with d ≥ 2: complete EFX, or the q_1 inequality
-- statement:
--   Lemma E.9 (arXiv:2606.18665v1, p. 51). Given an allocation in main case D with $d\ge2$, either we can construct a complete EFX allocation, or $b_{p,q_1}\cup a_{q_1,q_d}\cup a_{q_1,q}\preceq_{q_1}a_{q_1,p}\cup b_{q_d,q_1}\cup b_{q,q_1}$.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
--   - reading: notation of Appendix E (p. 46): root p resenting q_1, …, q_k sorted increasingly by v_p(a_{p,q_i}); other agents r_1, …, r_ℓ sorted increasingly by v_q(a_{q,r_j}); d = k − 1, q = q_k → CaseDSetup p d q l r with q : Fin (d+1) → agents (paper q_i = q (i−1), q = q (Fin.last d)) and r : Fin l → agents (paper r_j = r (j−1)); the statement holds for every such labelling (ties in the sorting); reason: the paper fixes one sorted labelling; any labelling with ties broken arbitrarily is covered
-- source:
--   arXiv:2606.18665v1, Lemma E.9, p. 51 (PDF 51)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.9 (arXiv:2606.18665v1, p. 51). Given an allocation in main case D (notation of
Appendix E), if `d ≥ 2`, then either we can construct a complete EFX allocation, or
`b_{p,q_1} ∪ a_{q_1,q_d} ∪ a_{q_1,q} ⪯_{q_1} a_{q_1,p} ∪ b_{q_d,q_1} ∪ b_{q,q_1}`. -/
theorem lemma_E_9 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) (hd : 2 ≤ d) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    I.v (q 0) (U.b p (q 0) ∪ U.a (q 0) (q ⟨d - 1, by omega⟩) ∪ U.a (q 0) (q (Fin.last d))) ≤
      I.v (q 0) (U.a (q 0) p ∪ U.b (q ⟨d - 1, by omega⟩) (q 0) ∪ U.b (q (Fin.last d)) (q 0)) := by sorry

end EFXMultigraph
