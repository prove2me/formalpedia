-- Prove2me | solution 2 for AbelianRamsey.killshot_run_1a0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:26:10.652608+00:00
-- url     : https://prove2.me/submissions/d6be0871-10af-41f5-946f-77a3a0b77c07

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (a : Nat) (ha : 3 ≤ a) :
    let m := (a + 4) / 3
    1 ≤ m ∧ 2 * m - 1 ≤ a ∧ 2 * m ≤ a + 1 ∧ a + 1 ≤ 3 * m - 1 ∧ 3 * m - 1 ≤ a + 3 := by
  dsimp only
  omega
