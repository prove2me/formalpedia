-- Prove2me | Theorems.hex_2c.hex_59.Thm_TransitiveTournamentPGST_tt3_switching_equivalence_neg_c3
-- name    : TransitiveTournamentPGST.tt3_switching_equivalence_neg_c3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:17:28.124789+00:00
-- url     : https://prove2.me/theorems/2c59ba3b-8dfa-59d3-900a-17cddce91448
-- title:
--   Tt3 switching equivalence neg c3: Theorem 2.2 (switching equivalence):
-- statement:
--   Theorem 2.2 (switching equivalence):
--       D * S_{TT_3} * D = - S_{C_3} for all i, j in {0, 1, 2}, where D = diag(1, -1, 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.tt3_switching_equivalence_neg_c3` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L103-L107

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.tt3_switching_equivalence_neg_c3 :
    ∀ i j : Fin 3, gauge3 i.val * sTT i.val j.val * gauge3 j.val = - sCycle3 i.val j.val := by sorry
