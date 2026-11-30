-- Prove2me | solution 1 for Scott1980.Neighborhood.polymorphicType_apply_mem_fix
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:15.424796+00:00
-- url     : https://prove2.me/submissions/77deacdd-aa06-4beb-8b72-dba94fc8e8d8

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem solution {d : ApproximableMap U U} (hd : IsPolymorphicType d)
    (z : U.Element) : subU.toElementMap (d.toElementMap z) = d.toElementMap z := by
  calc subU.toElementMap (d.toElementMap z)
      = (subU.comp d).toElementMap z := (toElementMap_comp subU d z).symm
    _ = (subU.comp (subU.comp (d.comp subU))).toElementMap z := by rw [hd]
    _ = ((subU.comp subU).comp (d.comp subU)).toElementMap z := by rw [← comp_assoc]
    _ = (subU.comp (d.comp subU)).toElementMap z := by rw [isProjection_subU.1]
    _ = d.toElementMap z := by rw [hd]
