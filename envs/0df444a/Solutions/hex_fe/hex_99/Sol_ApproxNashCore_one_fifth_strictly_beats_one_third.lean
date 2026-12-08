-- Prove2me | solution 1 for ApproxNashCore.one_fifth_strictly_beats_one_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:14:04.811597+00:00
-- url     : https://prove2.me/submissions/4736242c-de8a-4c51-b405-36bc64044be9

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem solution (P : Int) (hP : 0 < P) :
    3 * P < 5 * P ∧ 15 * (P / 5) ≤ 3 * P := by
  omega
