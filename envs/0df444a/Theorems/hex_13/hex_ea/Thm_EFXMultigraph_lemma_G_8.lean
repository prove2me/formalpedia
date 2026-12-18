-- Prove2me | Theorems.hex_13.hex_ea.Thm_EFXMultigraph_lemma_G_8
-- name    : EFXMultigraph.lemma_G_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:09.020687+00:00
-- url     : https://prove2.me/theorems/13ea3e10-cce0-5593-bd4a-617157e876a7
-- title:
--   Lemma G.8 — update F2 preserves FP1 and FP3–FP8 and strictly reduces the number of resented agents
-- statement:
--   Lemma G.8 (arXiv:2606.18665v1, p. 62). If (F2) is executed on an allocation satisfying FP1 and FP3–FP8, the result still satisfies FP1 and FP3–FP8 and has strictly fewer resented agents.
--
--   Differences from the source:
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
-- source:
--   arXiv:2606.18665v1, Lemma G.8, p. 62 (PDF 62)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.8 (arXiv:2606.18665v1, p. 62). If update (F2) is executed on an allocation `X` satisfying
FP1 and FP3–FP8 (with respect to `(k, u, v)`), the result still satisfies FP1 and FP3–FP8 and has
strictly fewer resented agents. -/
theorem lemma_G_8 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (k u v : Fin n) (hFP : FP1and3to8 U X k u v) (p q : Fin n)
    (hF2 : F2Pre U X p q) :
    FP1and3to8 U (updateF2 U X p q) k u v ∧
      (resentedSet U (updateF2 U X p q)).card < (resentedSet U X).card := by sorry

end EFXMultigraph
