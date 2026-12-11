-- Prove2me | solution 2 for CommutatorMagic.threshold_CS_exact_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:40:32.318942+00:00
-- url     : https://prove2.me/submissions/420af111-e7c7-49f0-a109-55cdc17da488

import Mathlib.Tactic

theorem solution :
    15 * (1 : Nat) ^ 1 > (5 : Nat) ^ 1 ∧
    15 * (1 : Nat) ^ 2 < (5 : Nat) ^ 2 := by norm_num
