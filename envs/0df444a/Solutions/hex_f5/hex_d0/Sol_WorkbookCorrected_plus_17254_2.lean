-- Prove2me | solution 2 for WorkbookCorrected.plus_17254
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:07.702262+00:00
-- url     : https://prove2.me/submissions/d17dfc35-f1d9-46ec-b0bc-a336b5781922

import Mathlib.Tactic.NormNum
theorem solution : 1 + 30 + 150 + 200 + 75 + 6 = 462 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
