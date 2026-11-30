-- Prove2me | solution 1 for Scott1980.Neighborhood.Example13.neighborhoodSystem.bot_lt_elemTwelve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:37.570964+00:00
-- url     : https://prove2.me/submissions/ac4d769b-2d73-42df-a643-d8f2998fe677

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ef.hex_f2.Def_Scott1980_Neighborhood_Example13
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example13
private theorem twelve_ne_master : twelve ≠ master := by
  intro h
  have hmem : (0 : Token) ∈ twelve := by
    rw [h]
    simp [master]
  simp [twelve] at hmem
namespace neighborhoodSystem
open NeighborhoodSystem
end neighborhoodSystem
end Scott1980.Neighborhood.Example13
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example13
open Scott1980.Neighborhood.Example13.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example13.neighborhoodSystem
theorem _root_.solution : bot < elemTwelve := by
  constructor
  · intro X hx
    rw [hx]
    exact Or.inl rfl
  · intro h
    have : bot.mem twelve := h twelve (Or.inr rfl)
    exact twelve_ne_master this
end Scott1980.Neighborhood.Example13.neighborhoodSystem
