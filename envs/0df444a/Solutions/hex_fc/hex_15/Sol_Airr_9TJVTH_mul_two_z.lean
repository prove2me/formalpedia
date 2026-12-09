-- Prove2me | solution 1 for Airr_9TJVTH.mul_two_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:17:53.985789+00:00
-- url     : https://prove2.me/submissions/f84133f0-7cd1-4a50-98ab-ca2cd6a0c0ba

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution (t : Nat) : t * 2 = t + t := by
  have h0 : t * 0 = 0 := rfl
  have h1 : t * 1 = t := by
    calc
      t * 1 = t * 0 + t := rfl
      _ = 0 + t := congrArg (· + t) h0
      _ = t := Nat.zero_add t
  calc
    t * 2 = t * 1 + t := rfl
    _ = t + t := congrArg (· + t) h1
