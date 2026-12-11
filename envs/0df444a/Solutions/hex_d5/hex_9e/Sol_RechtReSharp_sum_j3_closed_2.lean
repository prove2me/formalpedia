-- Prove2me | solution 2 for RechtReSharp.sum_j3_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:42:45.099742+00:00
-- url     : https://prove2.me/submissions/0d86c1d3-4a81-496c-9765-9510830d6c30

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    4 * powSum 3 k = (k : Int) * (k : Int) * ((k : Int) - 1) * ((k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ m ih =>
    simp only [powSum]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have hp : ((m : Int) ^ 3) = (m : Int) * (m : Int) * (m : Int) := by grind
    rw [hcast, hp]; grind
