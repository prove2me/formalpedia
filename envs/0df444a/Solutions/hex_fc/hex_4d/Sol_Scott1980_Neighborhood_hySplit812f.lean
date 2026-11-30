-- Prove2me | solution 1 for Scott1980.Neighborhood.hySplit812f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:18:56.526269+00:00
-- url     : https://prove2.me/submissions/6a2eaa15-7e8e-4297-aff9-f1197e254a84

import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2
import Definitions.hex_ea.hex_07.Def_Scott1980_Neighborhood_VDiff
import Definitions.hex_15.hex_bf.Def_Scott1980_Neighborhood_Exercise812f
import Theorems.hex_42.hex_e7.Thm_P2M_Scott1980_Neighborhood_ComputableBisection_splitFromBisection_isSplitSpec__ed0a5b166abf
import Theorems.hex_1c.hex_f7.Thm_Scott1980_Neighborhood_U_noMinimal
import Theorems.hex_eb.hex_16.Thm_Scott1980_Neighborhood_V_diffClosed
import Theorems.hex_99.hex_30.Thm_Scott1980_Neighborhood_V_isPositive
import Theorems.hex_64.hex_68.Thm_Scott1980_Neighborhood_V_noMinimal


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : SplitSpec' U splitX812f :=
  ComputableBisection.splitFromBisection_isSplitSpec' VComputablePresentation V_isComputableDiff
    UBisection2 U_noMinimal V_isPositive V_noMinimal V_diffClosed
    (fun j => (U_mem_UX j).2.1.ne_empty)
end Scott1980.Neighborhood
