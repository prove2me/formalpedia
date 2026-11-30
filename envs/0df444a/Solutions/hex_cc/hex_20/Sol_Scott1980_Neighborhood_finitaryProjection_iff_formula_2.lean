-- Prove2me | solution 2 for Scott1980.Neighborhood.finitaryProjection_iff_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:02.879009+00:00
-- url     : https://prove2.me/submissions/bf42fab2-927b-4707-83d6-31011ca0fda9

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_36.hex_67.Thm_Scott1980_Neighborhood_isFinitaryProjection_of_formula
import Theorems.hex_aa.hex_d7.Thm_Scott1980_Neighborhood_formula_of_isFinitaryProjection

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution (a : ApproximableMap E E) :
    IsFinitaryProjection a ↔ ∀ (x : E.Element) {Y : Set α}, (a.toElementMap x).mem Y ↔
      E.mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ a.rel X X :=
  ⟨fun h => formula_of_isFinitaryProjection h, fun hii => isFinitaryProjection_of_formula a hii⟩
end Scott1980.Neighborhood
