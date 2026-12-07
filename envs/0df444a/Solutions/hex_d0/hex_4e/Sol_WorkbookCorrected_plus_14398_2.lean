-- Prove2me | solution 2 for WorkbookCorrected.plus_14398
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.576042+00:00
-- url     : https://prove2.me/submissions/ae2ae8b2-cc33-4868-b15a-c0d88bd27340

import Mathlib.Tactic.NormNum
theorem solution : 37^2 + 36^2 = 2665 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
