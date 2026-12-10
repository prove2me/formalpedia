-- Prove2me | Theorems.hex_0d.hex_b6.Thm_TransitiveTournamentPGST_drt_peak_strictly_less_than_one
-- name    : TransitiveTournamentPGST.drt_peak_strictly_less_than_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:19:16.457993+00:00
-- url     : https://prove2.me/theorems/0db62a6d-f85b-50d8-b8b8-a40c35ff3648
-- title:
--   Drt peak strictly less than one (ARR-2026-16KFYS68269MTVAE)
-- statement:
--   Formalized theorem `TransitiveTournamentPGST.drt_peak_strictly_less_than_one` from **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L446-L458

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.drt_peak_strictly_less_than_one (n : Nat) (hn : n ≥ 4) :
    n + 1 < (n - 1) * (n - 1) := by sorry
