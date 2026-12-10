-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.creutz_ratio_exact_perimeter_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:53:45.821289+00:00
-- url     : https://prove2.me/submissions/3ec2326d-6099-45d5-8a0a-377086b3f0fc

import Mathlib.Tactic.Ring
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (c0 mu sigma R T : Int) :
    negLogWilson c0 mu sigma R T + negLogWilson c0 mu sigma (R - 1) (T - 1)
    - negLogWilson c0 mu sigma R (T - 1) - negLogWilson c0 mu sigma (R - 1) T = sigma := by
  unfold negLogWilson
  ring
