-- Prove2me | Theorems.hex_1b.hex_ae.Thm_TransitiveTournamentPGST_tt6_ceiling_strictly_below_one
-- name    : TransitiveTournamentPGST.tt6_ceiling_strictly_below_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:19:04.54455+00:00
-- url     : https://prove2.me/theorems/1bae515d-4253-5151-b9e1-2d9864d469ad
-- title:
--   Tt6 ceiling strictly below one: Theorem 4.1(b) algebraic ceiling verification:
-- statement:
--   Theorem 4.1(b) algebraic ceiling verification:
--       Let F^2 = (789 + 43*sqrt(129)) / 1536. Prove strictly F^2 < 1 (and in fact F^2 < 84/100).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.tt6_ceiling_strictly_below_one` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L432-L437

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.tt6_ceiling_strictly_below_one :
    (43 * 43 * 129 : Nat) < (1536 - 789) * (1536 - 789) ∧
    (43 * 43 * 129 : Nat) < (1290 - 789) * (1290 - 789) := by sorry
