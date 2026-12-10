-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm14_cm_virial_pair_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:35:41.246862+00:00
-- url     : https://prove2.me/submissions/e8988473-16bb-4576-b8b1-9f51dd44fbe2

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (ui uj : Int) :
    ui * (ui - uj) - uj * (ui - uj) = (ui - uj) * (ui - uj) := by
  rw [← Int.sub_mul]
