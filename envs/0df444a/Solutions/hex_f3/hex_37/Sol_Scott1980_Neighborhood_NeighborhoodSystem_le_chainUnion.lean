-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.le_chainUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:58:41.503137+00:00
-- url     : https://prove2.me/submissions/70af9357-8ce3-4f15-a0fd-38cd49a6439d

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic
import Definitions.hex_8d.hex_80.Def_Scott1980_Neighborhood_Exercise124

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (C : Set V.Element) (hne : C.Nonempty) (hchain : IsChain (· ≤ ·) C)
    {x : V.Element} (hx : x ∈ C) : x ≤ V.chainUnion C hne hchain :=
  fun _ hX => ⟨x, hx, hX⟩
end Scott1980.Neighborhood.NeighborhoodSystem
