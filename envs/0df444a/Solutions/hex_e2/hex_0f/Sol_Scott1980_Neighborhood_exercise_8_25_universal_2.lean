-- Prove2me | solution 2 for Scott1980.Neighborhood.exercise_8_25_universal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:45.826768+00:00
-- url     : https://prove2.me/submissions/684a038b-2ac5-4ec2-8dd4-8cc85aaa0394

import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Definitions.hex_85.hex_72.Def_Scott1980_Neighborhood_Exercise825
import Theorems.hex_2f.hex_6a.Thm_Scott1980_Neighborhood_U_trianglelefteq_Dsol


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution : U ⊴ fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)) :=
  U_trianglelefteq_Dsol
end Scott1980.Neighborhood
