-- Prove2me | solution 1 for ManyPts.herm_F9
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:44.066652+00:00
-- url     : https://prove2.me/submissions/5b6c9bff-3ded-43df-a0de-104a0bd7f510

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution  : projPoints 3 0 1 4 = 28 := by decide
