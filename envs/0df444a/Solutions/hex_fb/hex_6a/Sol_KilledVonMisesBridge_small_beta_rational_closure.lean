-- Prove2me | solution 1 for KilledVonMisesBridge.small_beta_rational_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:10:31.618207+00:00
-- url     : https://prove2.me/submissions/e1f98a04-fc5b-4ba7-ba96-8ac025ddb2e6

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution :
    (1001 ^ 8 * 100 < 101 * 1000 ^ 8) ∧
    (101 * 1000000 < 100 * 4 * 40 ^ 4) ∧
    (2 * 7 ^ 7 < 6 ^ 7 * 40 ^ 4) ∧
    (646 * 101 * 6 ^ 7 * 2 * 1000 < 1000 * 100 * 40 ^ 8) ∧
    (761 * 1000000 < 1000 * 40 ^ 4 * 999999) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
