-- Prove2me | solution 1 for Scott1980.Neighborhood.exercise_8_25_universal
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:52.059812+00:00
-- url     : https://prove2.me/submissions/3a1ee52e-7ace-4e2d-bb70-64e99dd5d041

import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Definitions.hex_85.hex_72.Def_Scott1980_Neighborhood_Exercise825
import Theorems.hex_2f.hex_6a.Thm_Scott1980_Neighborhood_U_trianglelefteq_Dsol
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem solution : U ⊴ fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)) := by
  exact U_trianglelefteq_Dsol
