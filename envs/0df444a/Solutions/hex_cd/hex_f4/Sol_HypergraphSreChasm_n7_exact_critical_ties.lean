-- Prove2me | solution 1 for HypergraphSreChasm.n7_exact_critical_ties
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:52:47.882616+00:00
-- url     : https://prove2.me/submissions/4f700a59-a437-4665-98ee-a1ea8f75707c

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    (1 * 1024 + 30 * 32 + 96 : Nat) = 65 * 32 ∧
    (63 * 32 + 64 : Nat) = 65 * 32 ∧
    (1024 + 65 : Nat) = 1089 ∧
    (33 * 33 : Nat) = 1089 ∧
    (128 * 1024 : Nat) = 2 ^ 17 ∧
    (1 * 512 + 126 * 8 : Nat) = 1520 ∧
    (13 * 64 + 82 * 8 + 32 : Nat) = 1520 ∧
    (512 + 1520 : Nat) = 127 * 16 ∧
    (128 * 32 : Nat) = 4096 := by
  decide
