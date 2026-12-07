-- Prove2me | solution 2 for WorkbookCorrected.plus_44878
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:13:29.02225+00:00
-- url     : https://prove2.me/submissions/0279af59-b93c-4aa3-8f43-c9f9cdd3dbef

import Mathlib.Tactic.NormNum
theorem solution : 646646 + 7461300 + 33575850 + 77597520 + 101846745 + 79081002 + 36611575 + 9909900 + 1486485 + 110110 + 3003 = 348330136 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
