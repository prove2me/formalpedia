-- Prove2me | solution 1 for Scott1980.Neighborhood.V_diffClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:18.656132+00:00
-- url     : https://prove2.me/submissions/6deb13a9-ec53-4bb6-8258-fab182585f64

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Theorems.hex_5a.hex_4b.Thm_Scott1980_Neighborhood_V_diff_mem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : V.DiffClosed := fun hX hY => V_diff_mem hX hY
end Scott1980.Neighborhood
