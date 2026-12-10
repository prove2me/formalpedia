-- Prove2me | solution 1 for HypergraphSreChasm.n7_renyi_regime_and_collisions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:53:04.548939+00:00
-- url     : https://prove2.me/submissions/54418e27-2413-4d9f-9b10-687b1c71001e

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution :
    (1 + 1 * 4 + 30 * 16 + 96 * 64 : Nat) = 6629 ∧
    (1 + 63 * 16 + 64 * 64 : Nat) = 5105 ∧
    (1 * 2 + 30 * 4 + 96 * 6 : Nat) = 698 ∧
    (63 * 4 + 64 * 6 : Nat) = 636 ∧
    592 * 1024 = 16384 * 37 ∧
    760 * 2048 = 16384 * 95 ∧
    (4928 : Nat) < 5168 ∧
    (4096 * 64 + 63 * 64 + 64 : Nat) < 4096 * 64 + 4096 + 30 * 64 + 96 ∧
    (382 : Nat) < 592 := by
  decide
