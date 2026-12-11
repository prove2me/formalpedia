-- Prove2me | solution 1 for CommutatorEuler.weyl_ratio_j2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:15:38.339151+00:00
-- url     : https://prove2.me/submissions/800972fe-fc14-4b99-873a-44fab0f38c38

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d : Int) :
    (d + 2) * (3 * (d * d * (d - 3) * (d + 1))) =
    3 * d * (d * (d - 3) * (d + 1) * (d + 2)) := by
  ac_rfl
