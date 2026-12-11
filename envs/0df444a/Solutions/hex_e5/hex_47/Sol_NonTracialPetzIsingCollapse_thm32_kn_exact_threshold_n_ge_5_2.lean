-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm32_kn_exact_threshold_n_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:02:59.042683+00:00
-- url     : https://prove2.me/submissions/2248d1f7-5c3b-45ab-bc3e-f09bc026789b

import Mathlib.Tactic
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX
open NonTracialPetzIsingCollapse
theorem solution (n : Int) :
    2 * (n - 2) * (n - 2) - (n - 1) * (n - 1) = (n - 3) * (n - 3) - 2 := by ring
