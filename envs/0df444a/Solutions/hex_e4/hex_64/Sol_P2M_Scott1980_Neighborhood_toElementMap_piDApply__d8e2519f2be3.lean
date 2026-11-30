-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_toElementMap_piDApply__d8e2519f2be3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:21:26.98613+00:00
-- url     : https://prove2.me/submissions/1481ea3e-9af0-459a-824a-84df59ad5313

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_85.hex_f7.Thm_Scott1980_Neighborhood_toElementMap_piDApply
import Theorems.hex_39.hex_60.Thm_Scott1980_Neighborhood_toElementMap_piDTypeMap

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d f : ApproximableMap U U) (t : U.Element) :
    (piDApply d f).toElementMap t =
      (piDType d (subU.toElementMap t)).toElementMap (f.toElementMap (subU.toElementMap t)) := by
  rw [toElementMap_piDApply, piDType, toElementMap_piDTypeMap]
end Scott1980.Neighborhood
