-- Prove2me | solution 1 for HypergraphSreChasm.gl6_exact_moments_and_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:51:29.927626+00:00
-- url     : https://prove2.me/submissions/0805e8d4-ddfa-4ea7-9143-97e59ac950b6

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    (64 + 63 * 4 : Nat) = 316 ∧
    316 * 1024 = 4096 * 79 ∧
    (316 : Nat) < 400 ∧
    (1 * 4096 + 1395 * 1408 + 54684 * 736 + 357120 * 484 + 166656 * 316 + 468720 * 400 : Nat)
      * 32768 = 2 ^ 20 * 4096 * 3473 := by
  decide
