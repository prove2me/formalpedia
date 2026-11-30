-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_piD_of_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:57:43.804905+00:00
-- url     : https://prove2.me/submissions/4b5897a9-485c-47eb-8012-df41abbacc8e

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_36.hex_67.Thm_Scott1980_Neighborhood_isFinitaryProjection_of_formula


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U)
    (hii : ∀ (x : (funSpace U U).Element) {Y}, ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X) :
    IsFinitaryProjection (piD d) :=
  isFinitaryProjection_of_formula (piD d) hii
end Scott1980.Neighborhood
