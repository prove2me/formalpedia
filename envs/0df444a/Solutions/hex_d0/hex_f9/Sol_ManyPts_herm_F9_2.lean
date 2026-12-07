-- Prove2me | solution 2 for ManyPts.herm_F9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:13.090815+00:00
-- url     : https://prove2.me/submissions/0ecdc32c-cf31-4fff-b1e4-505635f5dd9d

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution  : projPoints 3 0 1 4 = 28 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
