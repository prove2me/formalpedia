-- Prove2me | Theorems.hex_42.hex_d0.Thm_EFXMultigraph_lemma_E_12
-- name    : EFXMultigraph.lemma_E_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:02.224807+00:00
-- url     : https://prove2.me/theorems/42d0634d-2947-5535-b268-c2666add891d
-- title:
--   Lemma E.12 — MinimalGreater_i(S, T) stays above T and is not strongly envied from T
-- statement:
--   Lemma E.12 (arXiv:2606.18665v1, p. 54). Given an agent $i$ and sets of goods $S,T$ with $S\succ_iT$, agent $i$ does not strongly envy $MinimalGreater_i(S,T)$ with respect to $T$, and $MinimalGreater_i(S,T)\succ_iT$.
--
--   Differences from the source:
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Lemma E.12, p. 54 (PDF 54)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.12 (arXiv:2606.18665v1, p. 54). Given an agent `i` and two sets of goods `S, T` with
`S ≻_i T`, agent `i` does not strongly envy `MinimalGreater_i(S, T)` with respect to `T`, and
`MinimalGreater_i(S, T) ≻_i T`. -/
theorem lemma_E_12 {n m : ℕ} (F : FairDivisionInstance n m) (i : Fin n)
    (hi : IsCancelable (F.v i)) (S T Y : Finset (Fin m)) (hST : F.v i T < F.v i S)
    (hY : IsMinimalGreater (F.v i) S T Y) :
    ¬ StronglyEnviesBundle (F.v i) T Y ∧ F.v i T < F.v i Y := by sorry

end EFXMultigraph
