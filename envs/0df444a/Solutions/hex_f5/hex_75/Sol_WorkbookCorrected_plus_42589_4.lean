-- Prove2me | solution 4 for WorkbookCorrected.plus_42589
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:31.926647+00:00
-- url     : https://prove2.me/submissions/b1f4dad4-81af-448d-9c1f-fcea9f078fd3

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
theorem solution : (5/22:ℚ) = (5/22:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
