-- Prove2me | solution 1 for Scott1980.Neighborhood.hii_hard_direction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:25:09.057456+00:00
-- url     : https://prove2.me/submissions/d75e47d5-7504-418d-9303-e904c8e6fcee

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_e1.hex_58.Thm_Scott1980_Neighborhood_exists_X_of_mem_stepFun

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U) (x : (funSpace U U).Element)
    {Y : Set (ApproximableMap U U)} (hYE : (funSpace U U).mem Y)
    (hmem : piDApply d (toApproxMap x) ∈ Y) :
    ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X := by
  obtain ⟨⟨L, _, rfl⟩, _⟩ := hYE
  exact exists_X_of_mem_stepFun d x L hmem
end Scott1980.Neighborhood
