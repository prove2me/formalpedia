-- Prove2me | solution 2 for WorkbookCorrected.plus_11129
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:16.074859+00:00
-- url     : https://prove2.me/submissions/83f077da-9da9-4bef-af37-ba10c9e894c0

import Mathlib.Tactic.NormNum
theorem solution : 1 + 21 + 70 + 84 + 45 + 11 + 1 = 233 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
