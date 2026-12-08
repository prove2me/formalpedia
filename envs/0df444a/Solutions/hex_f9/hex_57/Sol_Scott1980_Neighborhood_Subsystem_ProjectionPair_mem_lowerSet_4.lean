-- Prove2me | solution 4 for Scott1980.Neighborhood.Subsystem.ProjectionPair.mem_lowerSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:16.963527+00:00
-- url     : https://prove2.me/submissions/4d7a863d-9482-4f30-b9b5-eb37e925e6d7

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair
theorem solution (P : ProjectionPair D E) {y : E.Element} {x : D.Element} :
    x ∈ P.lowerSet y ↔ P.inj.toElementMap x ≤ y := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold P.lowerSet; try unfold P.inj.toElementMap; first | tauto | simp_all | grind | aesop)
