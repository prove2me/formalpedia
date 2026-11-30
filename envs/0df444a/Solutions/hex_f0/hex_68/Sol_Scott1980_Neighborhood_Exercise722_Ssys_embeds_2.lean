-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.Ssys_embeds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:09:28.065258+00:00
-- url     : https://prove2.me/submissions/1bf9f237-7603-4d75-a386-7f55df68725e

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_dd.hex_c2.Def_Scott1980_Neighborhood_PalomarExamples
import Theorems.hex_20.hex_ae.Thm_Scott1980_Neighborhood_theorem_8_8


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise722
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution : Ssys ⊴ U :=
  theorem_8_8 Ssys
end Scott1980.Neighborhood.Exercise722
