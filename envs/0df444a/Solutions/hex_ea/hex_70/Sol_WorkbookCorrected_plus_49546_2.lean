-- Prove2me | solution 2 for WorkbookCorrected.plus_49546
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:44.103558+00:00
-- url     : https://prove2.me/submissions/eea0feaa-cb81-4046-991a-d987dc8516ea

import Mathlib.Tactic.NormNum
theorem solution : 10 + 13 + 16 + 19 + 22 + 25 + 28 + 31 + 34 + 37 + 40 + 43 = 318 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
