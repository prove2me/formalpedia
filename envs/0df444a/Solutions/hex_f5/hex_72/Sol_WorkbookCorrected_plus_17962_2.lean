-- Prove2me | solution 2 for WorkbookCorrected.plus_17962
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.088187+00:00
-- url     : https://prove2.me/submissions/e1764c07-8430-4fd5-969b-9bd2224a64e4

import Mathlib.Tactic.NormNum
theorem solution : 10^4 = 10000 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
