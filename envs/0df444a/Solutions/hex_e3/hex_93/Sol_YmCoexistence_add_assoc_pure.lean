-- Prove2me | solution 1 for YmCoexistence.add_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:22:02.210065+00:00
-- url     : https://prove2.me/submissions/0bac7778-0cf0-43c5-ac5e-d25412510b48

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  omega
