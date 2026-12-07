-- Prove2me | solution 2 for WorkbookCorrected.plus_73622
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:00.012474+00:00
-- url     : https://prove2.me/submissions/52308967-aa16-4d9e-85a7-0aa721b9222a

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 16 4) = (Nat.choose (12+4) 4) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
