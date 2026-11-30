-- Prove2me | solution 1 for Scott1980.Neighborhood.Isomorphic.refl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:40:25.224053+00:00
-- url     : https://prove2.me/submissions/97b72511-b095-45d8-a879-6e0be81fa631

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
namespace Isomorphic
theorem _root_.solution {α : Type*} (V : NeighborhoodSystem α) : V ≅ᴰ V :=
  ⟨OrderIso.refl _⟩
end Isomorphic
end Scott1980.Neighborhood
