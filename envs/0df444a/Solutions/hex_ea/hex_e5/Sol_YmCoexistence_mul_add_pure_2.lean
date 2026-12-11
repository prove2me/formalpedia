-- Prove2me | solution 2 for YmCoexistence.mul_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:16:17.518218+00:00
-- url     : https://prove2.me/submissions/bf043675-a455-4d79-b9ba-18e49a778791

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_01.hex_c4.Thm_YmCoexistence_add_mul_pure
import Theorems.hex_ed.hex_b6.Thm_YmCoexistence_mul_comm_pure

open YmCoexistence

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [mul_comm_pure a (b + c), add_mul_pure, mul_comm_pure b a, mul_comm_pure c a]
