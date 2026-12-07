-- Prove2me | solution 2 for WorkbookCorrected.plus_77340
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:19:42.152897+00:00
-- url     : https://prove2.me/submissions/e13c4018-c48b-4fb1-8153-e69f0f53c57f

import Mathlib.Tactic.NormNum
theorem solution : 7888609052210118054117285652827862296732064351090230047702789306640624 = 7888609052210118054117285652827862296732064351090230047702789306640624 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
