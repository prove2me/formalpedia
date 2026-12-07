-- Prove2me | solution 2 for WorkbookCorrected.plus_68777
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:10.099631+00:00
-- url     : https://prove2.me/submissions/1b87fb2d-a35b-4f09-9f64-89164aec723a

import Mathlib.Data.Nat.Totient
theorem solution : Nat.totient 462 = 120 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
