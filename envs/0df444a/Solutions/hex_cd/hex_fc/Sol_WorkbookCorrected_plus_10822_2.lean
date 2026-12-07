-- Prove2me | solution 2 for WorkbookCorrected.plus_10822
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.245006+00:00
-- url     : https://prove2.me/submissions/e4a95565-e34e-4dd5-b50d-9da8434fd91a

import Mathlib.Tactic.NormNum
theorem solution : 499500 = 499500 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
