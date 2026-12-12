-- Prove2me | solution 1 for QuditBH.bell_nuclear_norm_exact
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:41.386943+00:00
-- url     : https://prove2.me/submissions/fa0fb699-7c46-4650-921d-24f65b401214

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (s1 s2 s3 : Int) :
    max (max (iabs (s1 - s2 + s3)) (iabs (-s1 + s2 + s3)))
        (max (iabs (s1 + s2 - s3)) (iabs (-s1 - s2 - s3))) =
    iabs s1 + iabs s2 + iabs s3 := by
  simp only [iabs, Int.max_def]
  repeat' split
  all_goals omega
