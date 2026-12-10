-- Prove2me | Theorems.hex_08.hex_27.Thm_TransitiveTournamentPGST_pgstOrder_pow2
-- name    : TransitiveTournamentPGST.pgstOrder_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:30.14449+00:00
-- url     : https://prove2.me/theorems/0827694c-1aee-54bd-be4e-1cb242284048
-- title:
--   Pgst Order pow2: Universal All-Pairs PGST for powers of 2: L(2^a) = 2^a
-- statement:
--   Universal All-Pairs PGST for powers of 2: L(2^a) = 2^a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.pgstOrder_pow2` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L315-L318

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.pgstOrder_pow2 (a : Nat) : pgstOrderFromOddPrimes (2 ^ a) [] = 2 ^ a := by sorry
