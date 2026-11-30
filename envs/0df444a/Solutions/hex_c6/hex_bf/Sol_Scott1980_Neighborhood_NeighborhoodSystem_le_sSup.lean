-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.le_sSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:17:36.901942+00:00
-- url     : https://prove2.me/submissions/94544d12-074e-4297-b3a5-a7e58bd1c332

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Theorems.hex_e0.hex_59.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sInf


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (X : Set V.Element) (hX : V.Bounded X) {x : V.Element} (hx : x ∈ X) :
    x ≤ V.sSup X hX :=
  V.le_sInf (V.upperBounds X) (V.upperBounds_nonempty hX) x (fun _ hy => hy x hx)
end Scott1980.Neighborhood.NeighborhoodSystem
