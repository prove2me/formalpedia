-- Prove2me | solution 1 for YmCoexistence.succ_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:21:56.245472+00:00
-- url     : https://prove2.me/submissions/519de340-fab0-49c3-bce7-286e9bee601a

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  omega
