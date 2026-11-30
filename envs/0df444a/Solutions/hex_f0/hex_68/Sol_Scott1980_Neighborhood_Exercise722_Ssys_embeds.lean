-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.Ssys_embeds
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:46.064769+00:00
-- url     : https://prove2.me/submissions/af5219cc-7b4e-44e0-b41b-1abf3ef2507b

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_dd.hex_c2.Def_Scott1980_Neighborhood_PalomarExamples
import Theorems.hex_f0.hex_93.Thm_Scott1980_Neighborhood_U_isUniversal
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise722

theorem solution : Ssys ⊴ U := by
  exact U_isUniversal Ssys
