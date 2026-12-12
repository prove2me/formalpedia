-- Prove2me | Theorems.hex_45.hex_a0.Thm_PermutationRootsConjTExt_gcd_succ_self
-- name    : PermutationRootsConjTExt.gcd_succ_self
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:11:17.251884+00:00
-- url     : https://prove2.me/theorems/45a02c1e-70d0-532d-94df-525c543fdcc6
-- title:
--   Gcd succ self: Theorem 6: Elementary coprimality of consecutive integers gcd(n + 1, n) = 1
-- statement:
--   Theorem 6: Elementary coprimality of consecutive integers gcd(n + 1, n) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutationRootsConjTExt.gcd_succ_self` from `lean/PermutationRootsConjTExt.lean` (`ARR-2026-2P7XZS5ZK68S4RP1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth ", AIRR.SCIENCE record ARR-2026-2P7XZS5ZK68S4RP1, https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/ — lean/PermutationRootsConjTExt.lean#L114-L120

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem PermutationRootsConjTExt.gcd_succ_self (n : Nat) : Nat.gcd (n + 1) n = 1 := by sorry
