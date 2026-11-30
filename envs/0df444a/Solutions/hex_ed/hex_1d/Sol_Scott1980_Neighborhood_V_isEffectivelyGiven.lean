-- Prove2me | solution 1 for Scott1980.Neighborhood.V_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:57.581667+00:00
-- url     : https://prove2.me/submissions/6b9bfff9-e468-4e17-aa3e-113656a4b662

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : V.IsEffectivelyGiven := ⟨VComputablePresentation⟩
end Scott1980.Neighborhood
