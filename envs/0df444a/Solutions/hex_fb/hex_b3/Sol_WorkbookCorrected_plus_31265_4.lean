-- Prove2me | solution 4 for WorkbookCorrected.plus_31265
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:50.2595+00:00
-- url     : https://prove2.me/submissions/fcafd20a-fd9c-4a91-810f-f52b58c88cb5

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
theorem solution : (81/1000:ℚ) = (81/1000:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
