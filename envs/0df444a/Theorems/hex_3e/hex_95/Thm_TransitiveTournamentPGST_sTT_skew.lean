-- Prove2me | Theorems.hex_3e.hex_95.Thm_TransitiveTournamentPGST_sTT_skew
-- name    : TransitiveTournamentPGST.sTT_skew
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:16:38.433087+00:00
-- url     : https://prove2.me/theorems/3e953356-0b14-583e-8b5c-44ad187c785e
-- title:
--   S TT skew: Entrywise skew-symmetry of S_{TT_n}
-- statement:
--   Entrywise skew-symmetry of S_{TT_n}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.sTT_skew` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L42-L50

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.sTT_skew (i j : Nat) : sTT i j = - sTT j i := by sorry
