-- Prove2me | solution 1 for F140GrassmannPolarSNF.q52_h34_levi_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:40:21.249103+00:00
-- url     : https://prove2.me/submissions/5c5f7d40-71e5-4078-ba03-981a748906c6

import Mathlib.Tactic

theorem solution : (42 + 10 + 5 + 8 + 6 + 1 : Int) = 27 + 45 := by
  norm_num
