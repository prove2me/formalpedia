-- Prove2me | solution 2 for QuditBH.bell_nuclear_norm_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:05:52.066859+00:00
-- url     : https://prove2.me/submissions/04e1ade4-6036-4bde-b1fc-a256a80c0899

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (s1 s2 s3 : Int) :
    max (max (iabs (s1 - s2 + s3)) (iabs (-s1 + s2 + s3)))
        (max (iabs (s1 + s2 - s3)) (iabs (-s1 - s2 - s3))) =
    iabs s1 + iabs s2 + iabs s3 := by
  unfold iabs
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega
