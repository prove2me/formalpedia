-- Prove2me | solution 1 for AbelianRamsey.killshot_run_1a0
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:22:39.961748+00:00
-- url     : https://prove2.me/submissions/d001de13-769c-4371-9b23-691e0aed9e8f

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (a : Nat) (ha : 3 ≤ a) :
    let m := (a + 4) / 3
    1 ≤ m ∧ 2 * m - 1 ≤ a ∧ 2 * m ≤ a + 1 ∧ a + 1 ≤ 3 * m - 1 ∧ 3 * m - 1 ≤ a + 3 := by
  dsimp only
  omega
