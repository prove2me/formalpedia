-- Prove2me | solution 2 for YmCoexistence.add_le_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:17:36.063627+00:00
-- url     : https://prove2.me/submissions/91183cba-0fd6-4cf8-bd3e-3a1eb596b45e

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_1f.hex_8f.Thm_YmCoexistence_add_le_add_left_pure
import Theorems.hex_b4.hex_34.Thm_YmCoexistence_add_le_add_right_pure

open YmCoexistence

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (add_le_add_right_pure c h1) (add_le_add_left_pure b h2)
