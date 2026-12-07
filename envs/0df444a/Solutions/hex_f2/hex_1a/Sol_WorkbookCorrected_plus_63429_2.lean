-- Prove2me | solution 2 for WorkbookCorrected.plus_63429
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.37827+00:00
-- url     : https://prove2.me/submissions/639b33e2-7b8f-499a-a217-84cd8133f69a

import Mathlib.Tactic.NormNum
theorem solution : 22100 = 22100 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
