-- Prove2me | Theorems.hex_32.hex_be.Thm_TransitiveTournamentPGST_euler_odd_shift_term_even
-- name    : TransitiveTournamentPGST.euler_odd_shift_term_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:12.6413+00:00
-- url     : https://prove2.me/theorems/32be5945-9bc7-596b-a44d-257e806a4245
-- title:
--   Euler odd shift term even: Because q is odd (q = 2k + 1), (q - 1) * d * n is ALWAYS divisible by 2 * n
-- statement:
--   Because q is odd (q = 2k + 1), (q - 1) * d * n is ALWAYS divisible by 2 * n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.euler_odd_shift_term_even` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L203-L212

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.euler_odd_shift_term_even (k n d : Nat) :
    (2 * n) ∣ (2 * k * d * n) := by sorry
