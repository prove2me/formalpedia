-- Prove2me | solution 2 for Scott1980.Neighborhood.polymorphicType_apply_mem_fix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:37.019419+00:00
-- url     : https://prove2.me/submissions/2a8a5ec9-4274-4e84-9ace-51953cb959f2

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_31.hex_3b.Thm_Scott1980_Neighborhood_toElementMap_mem_fix_of_isRetraction_sandwich

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution {d : ApproximableMap U U} (hd : IsPolymorphicType d)
    (z : U.Element) : subU.toElementMap (d.toElementMap z) = d.toElementMap z := by
  have h := toElementMap_mem_fix_of_isRetraction_sandwich isProjection_subU.1 (g := d) z
  rwa [hd] at h
end Scott1980.Neighborhood
