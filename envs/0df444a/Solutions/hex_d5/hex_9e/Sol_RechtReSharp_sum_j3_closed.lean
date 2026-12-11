-- Prove2me | solution 1 for RechtReSharp.sum_j3_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:40:02.804971+00:00
-- url     : https://prove2.me/submissions/ffbb9915-a657-4e60-b3ed-de89b4cb5129

import Mathlib
import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    4 * powSum 3 k = (k : Int) * (k : Int) * ((k : Int) - 1) * ((k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ n ih => simp only [powSum]; push_cast; nlinarith [ih]
