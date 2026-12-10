-- Prove2me | Theorems.hex_3d.hex_91.Thm_TransitiveTournamentPGST_oddLiftHalf_double_odd
-- name    : TransitiveTournamentPGST.oddLiftHalf_double_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:24.078958+00:00
-- url     : https://prove2.me/theorems/3d912d0c-78df-550a-9821-377b1c96a862
-- title:
--   Odd Lift Half double odd (ARR-2026-16KFYS68269MTVAE)
-- statement:
--   Formalized theorem `TransitiveTournamentPGST.oddLiftHalf_double_odd` from **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L230-L235

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.oddLiftHalf_double_odd (n d : Nat) (hn : n % 2 = 1) (hd : d % 2 = 1) :
    2 * oddLiftHalf n d = d + n := by sorry
