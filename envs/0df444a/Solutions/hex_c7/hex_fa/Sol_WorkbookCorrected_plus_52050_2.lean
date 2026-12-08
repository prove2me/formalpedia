-- Prove2me | solution 2 for WorkbookCorrected.plus_52050
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:23:14.882336+00:00
-- url     : https://prove2.me/submissions/b0b3214d-77c5-473a-8697-f4984e714033

import Mathlib.Tactic.NormNum
theorem solution : 1 + 25 + 300 + 2300 + 12650 + 53130 + 177100 + 480700 + 1081575 + 2042975 + 3268760 + 4457400 + 5200300 + 5200300 + 4457400 + 3268760 + 2042975 + 1081575 + 480700 + 177100 + 53130 + 12650 + 2300 + 300 + 25 + 1 = 2 ^ 25 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
