-- Prove2me | solution 1 for OV80.v2_lt_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:18:34.329592+00:00
-- url     : https://prove2.me/submissions/306b2193-df8f-4c9b-883c-6949ed99614e

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_b4.hex_5e.Thm_OV80_lt_of_pow2_lt
import Theorems.hex_48.hex_2d.Thm_OV80_lt_two_pow
import Theorems.hex_86.hex_3a.Thm_OV80_pow_v2_le

open OV80

theorem solution (d : Nat) (hd : d > 0) : v2 d < d := by
  have h1 : 2 ^ v2 d ≤ d := pow_v2_le d hd
  have h2 : d < 2 ^ d := lt_two_pow d
  have h3 : 2 ^ v2 d < 2 ^ d := Nat.lt_of_le_of_lt h1 h2
  exact lt_of_pow2_lt h3
