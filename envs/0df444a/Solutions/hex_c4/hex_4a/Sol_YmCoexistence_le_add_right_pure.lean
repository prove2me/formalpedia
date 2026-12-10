-- Prove2me | solution 1 for YmCoexistence.le_add_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:21:53.161104+00:00
-- url     : https://prove2.me/submissions/164c6788-5fe9-4290-be7d-515e292d9251

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) : a ≤ a + b := by
  omega
