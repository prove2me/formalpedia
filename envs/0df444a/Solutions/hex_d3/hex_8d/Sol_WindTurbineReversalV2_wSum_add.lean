-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:06:22.932927+00:00
-- url     : https://prove2.me/submissions/c7786b8b-2719-45fc-b5a2-a55a465e86c6

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w f g : Nat → Int) (n : Nat) :
    wSum w (fun i => f i + g i) n = wSum w f n + wSum w g n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih => simp only [wSum, ih]; grind
