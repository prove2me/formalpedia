-- Prove2me | solution 1 for Scott1980.Neighborhood.Example12.neighborhoodSystem.bot_lt_elemOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:34.075908+00:00
-- url     : https://prove2.me/submissions/b993a0b1-ab45-4299-a8f6-6b358a1811ab

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example12
private theorem one_ne_master : one ≠ master := by
  intro h
  have : (0 : Token) ∈ one := h ▸ (by simp [master])
  simp [one] at this
namespace neighborhoodSystem
open NeighborhoodSystem
end neighborhoodSystem
end Scott1980.Neighborhood.Example12
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example12.neighborhoodSystem
theorem _root_.solution : bot < elemOne := by
  constructor
  · intro X hx; exact Or.inl hx
  · intro h
    have : bot.mem one := h one (Or.inr rfl)
    have hm : one = master := this
    exact one_ne_master hm
end Scott1980.Neighborhood.Example12.neighborhoodSystem
