-- Prove2me | solution 2 for WorkbookCorrected.plus_14183
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:40.258027+00:00
-- url     : https://prove2.me/submissions/99f74496-2c0a-430b-ab54-d431ab459c08

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
theorem solution : (3999999/2000:ℚ) = (3999999/2000:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
