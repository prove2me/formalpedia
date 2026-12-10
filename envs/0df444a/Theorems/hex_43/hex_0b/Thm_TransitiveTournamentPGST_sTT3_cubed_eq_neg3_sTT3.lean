-- Prove2me | Theorems.hex_43.hex_0b.Thm_TransitiveTournamentPGST_sTT3_cubed_eq_neg3_sTT3
-- name    : TransitiveTournamentPGST.sTT3_cubed_eq_neg3_sTT3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:17:43.228646+00:00
-- url     : https://prove2.me/theorems/430b8cf7-df7a-596b-91aa-699bb7589e8a
-- title:
--   S TT3 cubed eq neg3 s TT3 (ARR-2026-16KFYS68269MTVAE)
-- statement:
--   Formalized theorem `TransitiveTournamentPGST.sTT3_cubed_eq_neg3_sTT3` from **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L122-L124

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.sTT3_cubed_eq_neg3_sTT3 :
    ∀ i j : Fin 3, matMul3 (matMul3 sTT3 sTT3) sTT3 i j = -3 * sTT3 i j := by sorry
