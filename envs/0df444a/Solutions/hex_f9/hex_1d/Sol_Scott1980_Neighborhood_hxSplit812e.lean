-- Prove2me | solution 1 for Scott1980.Neighborhood.hxSplit812e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:29:15.99892+00:00
-- url     : https://prove2.me/submissions/f3ae1540-eb71-4f90-8edd-eb37c6285000

import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_2c.hex_c1.Def_Scott1980_Neighborhood_Exercise812eD
import Theorems.hex_42.hex_e7.Thm_P2M_Scott1980_Neighborhood_ComputableBisection_splitFromBisection_isSplitSpec__ed0a5b166abf
import Theorems.hex_99.hex_09.Thm_Scott1980_Neighborhood_U_diffClosed
import Theorems.hex_eb.hex_87.Thm_Scott1980_Neighborhood_U_isPositive
import Theorems.hex_1c.hex_f7.Thm_Scott1980_Neighborhood_U_noMinimal
import Theorems.hex_64.hex_68.Thm_Scott1980_Neighborhood_V_noMinimal


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : SplitSpec' V splitX812e :=
  ComputableBisection.splitFromBisection_isSplitSpec' UComputablePresentation U_isComputableDiff
    B812e V_noMinimal U_isPositive U_noMinimal U_diffClosed (fun j => (VX_nonempty j).ne_empty)
end Scott1980.Neighborhood
