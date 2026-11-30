-- Prove2me | solution 1 for Scott1980.Neighborhood.Sub8_6.isFinitaryProjection_subApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:23.121131+00:00
-- url     : https://prove2.me/submissions/04ba9322-b012-4037-bbc1-be77ecfc5441

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Theorems.hex_48.hex_78.Thm_Scott1980_Neighborhood_Sub8_6_isProjection_subApprox
import Theorems.hex_17.hex_15.Thm_Scott1980_Neighborhood_Sub8_6_isFinitary_subApprox

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6
namespace Scott1980.Neighborhood.Sub8_6
theorem _root_.solution : IsFinitaryProjection (subApprox (E := E)) :=
  ⟨isProjection_subApprox, isFinitary_subApprox⟩
end Scott1980.Neighborhood.Sub8_6
