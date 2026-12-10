-- Prove2me | Theorems.hex_0a.hex_41.Thm_seed_bb1_encoding_legendre_all_iff
-- name    : seed_bb1_encoding_legendre_all_iff
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:43.608898+00:00
-- url     : https://prove2.me/theorems/0a417de0-92c3-5a7b-a30b-a6a5f803815a
-- title:
--   Legendre conjecture and BB(1) nonhalting
-- statement:
--   The assertion of a prime between every consecutive pair of positive squares is equivalent to universal nonhalting of the encoded finite counterexample tests. The equivalence does not establish the conjecture.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
open SeedBB1Encoding

theorem seed_bb1_encoding_legendre_all_iff :
    (∀ n : Nat, 1 ≤ n → ¬ ∃ t : Nat,
      (SeedBB1.run (legendreMachine n) t).halted = true) ↔
    (∀ n : Nat, 1 ≤ n →
      ∃ p ∈ Set.Ioo (n^2) ((n+1)^2), Nat.Prime p) := by sorry
