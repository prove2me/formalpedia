-- Prove2me | solution 1 for Scott1980.Neighborhood.U_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:03:04.333374+00:00
-- url     : https://prove2.me/submissions/38ae2a16-c64a-4fd3-8c68-880ea6d6ecd3

import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : U.IsEffectivelyGiven := ⟨UComputablePresentation⟩
end Scott1980.Neighborhood
