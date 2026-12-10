-- Prove2me | Theorems.hex_31.hex_61.Thm_seed_bb1_encoding_gold_h1_iff
-- name    : seed_bb1_encoding_gold_h1_iff
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:39.320347+00:00
-- url     : https://prove2.me/theorems/31616e7e-2ffc-5db8-9924-97866d883095
-- title:
--   Goldbach first residue class and BB(1) nonhalting
-- statement:
--   The original residue-class hypothesis for integers 4k+4 is equivalent to nonhalting of the corresponding encoded machine for every k. This is an equivalence, not a proof of either side.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
open SeedBB1Encoding

theorem seed_bb1_encoding_gold_h1_iff :
    (∀ k : Nat, ¬ ∃ t : Nat, (SeedBB1.run (goldMachine (4*k+4)) t).halted = true) ↔
    (∀ k : Nat, (!decide (∃ p : Fin (4*k+5), ∃ q : Fin (4*k+5),
      Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4*k+4 = p.val+q.val)) = false) := by sorry
