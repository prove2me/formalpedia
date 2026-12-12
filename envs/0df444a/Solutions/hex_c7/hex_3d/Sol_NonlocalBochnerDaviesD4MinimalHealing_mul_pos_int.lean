-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:03:01.286216+00:00
-- url     : https://prove2.me/submissions/448c824e-4f78-426a-880b-9d60ae19aa90

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 :=
  Int.mul_pos ha hb
