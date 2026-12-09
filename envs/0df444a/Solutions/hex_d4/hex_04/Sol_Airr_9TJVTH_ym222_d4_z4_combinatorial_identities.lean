-- Prove2me | solution 1 for Airr_9TJVTH.ym222_d4_z4_combinatorial_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:17:30.8415+00:00
-- url     : https://prove2.me/submissions/b5d2e3ce-d254-4416-b2c2-91eb5e553b77

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution :
    (4 * (6 - 1) = 20) ∧
    (1 + 4 * (6 - 1) = 21) ∧
    (3 * (8 - 1) = 21) ∧
    (1 + 3 * (8 - 1) = 22) ∧
    (48 = 2 * (4 * 3 * 2)) := by decide
