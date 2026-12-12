-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_choi_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:18:26.948078+00:00
-- url     : https://prove2.me/submissions/bbcc335b-b45a-4b47-b897-d40913a4ac77

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (n : Int) :
    2 * (n * (n - 1)) + 2 * (n * (n + 1)) + n * (n - 1) + n * (n + 1) = 6 * n * n := by
  grind
