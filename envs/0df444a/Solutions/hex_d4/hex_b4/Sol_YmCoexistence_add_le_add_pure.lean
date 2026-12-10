-- Prove2me | solution 1 for YmCoexistence.add_le_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:23:29.351661+00:00
-- url     : https://prove2.me/submissions/0e71915f-6c6a-4151-87be-77a1691be3dc

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  omega
