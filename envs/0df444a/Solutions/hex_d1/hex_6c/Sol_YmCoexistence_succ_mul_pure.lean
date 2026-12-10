-- Prove2me | solution 1 for YmCoexistence.succ_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:23:32.237585+00:00
-- url     : https://prove2.me/submissions/3a605187-a2db-4d32-90c8-7bfe1b8751d4

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := by
  exact Nat.succ_mul a b
