-- Prove2me | Theorems.hex_05.hex_cc.Thm_NevoPeevaHallEngine_gapFree_nonisolated_dist_le_three
-- name    : NevoPeevaHallEngine.gapFree_nonisolated_dist_le_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:51:35.332707+00:00
-- url     : https://prove2.me/theorems/05cc1750-7493-5d12-94cc-ee647cf78ced
-- title:
--   Gap Free nonisolated dist le three: Theorem 2.6a (Core of Lemma 12): In every finite gap-free graph `G`, any two non-isolated
-- statement:
--   Theorem 2.6a (Core of Lemma 12): In every finite gap-free graph `G`, any two non-isolated
--       vertices `u1, u2` lie at distance `≤ 3` (hence in the SAME connected component).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.gapFree_nonisolated_dist_le_three` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L769-L787

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.gapFree_nonisolated_dist_le_three {n : Nat} (G : SimpleGraph n) (hgf : IsGapFree G)
    (u1 v1 u2 v2 : Fin n) (he1 : G.adj u1 v1 = true) (he2 : G.adj u2 v2 = true) :
    DistLeThree G u1 u2 := by sorry
