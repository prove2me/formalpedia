-- Prove2me | solution 1 for Airr_8SKAEV.pow3_even_mod4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:48:31.083783+00:00
-- url     : https://prove2.me/submissions/52656c1b-6101-4bfb-a97c-17b4bda364d1

import Mathlib
import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) : 3 ^ (2 * s) % 4 = 1 := by
  rw [pow_mul]; norm_num [Nat.pow_mod]
