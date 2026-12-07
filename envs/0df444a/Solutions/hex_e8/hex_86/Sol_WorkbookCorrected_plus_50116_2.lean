-- Prove2me | solution 2 for WorkbookCorrected.plus_50116
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.095551+00:00
-- url     : https://prove2.me/submissions/7f3d5a66-88ec-4098-b881-d0fbbd44595e

import Mathlib.Tactic.NormNum
theorem solution : 5 ^ 5 = 3125 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
