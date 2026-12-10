-- Prove2me | solution 1 for CurvedGaugeTricklingDown.frustration_index_z2_cleared_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:10:34.616652+00:00
-- url     : https://prove2.me/submissions/b3d69461-57fb-4004-81e3-574489937b19

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D nu : Int) :
    2 * (D + nu) - 2 * nu = 2 * D := by
  omega
