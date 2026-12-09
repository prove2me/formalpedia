-- Prove2me | solution 1 for Airr_9TJVTH.two_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:18:10.559245+00:00
-- url     : https://prove2.me/submissions/ecb15661-2ba6-47fc-9bf3-f4308c02d2e2

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_fc.hex_15.Thm_Airr_9TJVTH_mul_two_z

open Airr_9TJVTH

theorem solution (t : Nat) : 2 * t = t + t :=
  (Nat.mul_comm 2 t).trans (mul_two_z t)
