-- Prove2me | solution 1 for ManyPts.herm_F25
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:46.554201+00:00
-- url     : https://prove2.me/submissions/eaea4450-9582-4a74-8528-1eaac87231dd

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : projPoints 5 0 2 6 = 126 := by decide
