-- Prove2me | solution 1 for WelshChromaticSharp.k3_int_pow_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:06:25.357339+00:00
-- url     : https://prove2.me/submissions/7741dd9b-453b-4dff-8f53-37d44da66ad3

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution (z : Int) : z ^ 2 = z * z := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
