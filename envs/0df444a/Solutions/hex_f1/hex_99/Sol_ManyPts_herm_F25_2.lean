-- Prove2me | solution 2 for ManyPts.herm_F25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:18.248217+00:00
-- url     : https://prove2.me/submissions/f93782f1-95bb-4d24-afbd-1cc48a391c98

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : projPoints 5 0 2 6 = 126 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
