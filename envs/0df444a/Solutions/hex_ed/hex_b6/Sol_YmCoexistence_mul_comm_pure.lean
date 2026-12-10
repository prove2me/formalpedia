-- Prove2me | solution 1 for YmCoexistence.mul_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:23:01.774772+00:00
-- url     : https://prove2.me/submissions/5c54b8ab-7606-4b43-be21-ab82186723a1

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) : a * b = b * a := by
  exact Nat.mul_comm a b
