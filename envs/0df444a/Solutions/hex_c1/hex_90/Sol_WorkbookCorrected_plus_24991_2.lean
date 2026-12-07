-- Prove2me | solution 2 for WorkbookCorrected.plus_24991
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:29.110094+00:00
-- url     : https://prove2.me/submissions/bac124d0-6cc0-4322-96dd-cfa055896d2f

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.factorial 1 + Nat.factorial 2 + Nat.factorial 3 + Nat.factorial 4 + Nat.factorial 5 = 153 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
