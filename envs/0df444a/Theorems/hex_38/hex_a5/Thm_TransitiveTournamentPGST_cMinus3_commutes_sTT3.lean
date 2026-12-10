-- Prove2me | Theorems.hex_38.hex_a5.Thm_TransitiveTournamentPGST_cMinus3_commutes_sTT3
-- name    : TransitiveTournamentPGST.cMinus3_commutes_sTT3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:17:36.961873+00:00
-- url     : https://prove2.me/theorems/38a52967-66e0-589d-8d48-30c3630ea896
-- title:
--   C Minus3 commutes s TT3: Explicit matrix commutation C_-^T * S_{TT_3} * C_- = S_{TT_3} using cMinus
-- statement:
--   Explicit matrix commutation C_-^T * S_{TT_3} * C_- = S_{TT_3} using cMinus.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.cMinus3_commutes_sTT3` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L117-L120

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.cMinus3_commutes_sTT3 :
    ∀ i j : Fin 3, matMul3 (matMul3 cMinus3T sTT3) cMinus3 i j = sTT3 i j := by sorry
