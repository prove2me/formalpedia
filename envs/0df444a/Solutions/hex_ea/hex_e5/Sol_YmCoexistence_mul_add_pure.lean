-- Prove2me | solution 1 for YmCoexistence.mul_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:26:58.768213+00:00
-- url     : https://prove2.me/submissions/4b789b31-e9cb-43b7-a064-2193299bd237

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.mul_add a b c
