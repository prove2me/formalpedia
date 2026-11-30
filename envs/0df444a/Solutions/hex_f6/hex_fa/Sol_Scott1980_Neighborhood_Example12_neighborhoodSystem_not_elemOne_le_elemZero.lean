-- Prove2me | solution 1 for Scott1980.Neighborhood.Example12.neighborhoodSystem.not_elemOne_le_elemZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:41:08.928135+00:00
-- url     : https://prove2.me/submissions/0dea05ce-7104-4332-850a-dd091352b0fb

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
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
private theorem zero_ne_one : zero ≠ (one : Set Token) := by
  intro h
  have h0 : (0 : Token) ∈ zero := by simp [zero]
  rw [h] at h0
  simp [one] at h0
end neighborhoodSystem
end Scott1980.Neighborhood.Example12
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example12.neighborhoodSystem
theorem _root_.solution : ¬ elemOne ≤ elemZero := by
  intro h
  rcases h one (Or.inr rfl) with h' | h'
  · exact one_ne_master h'
  · exact zero_ne_one h'.symm
end Scott1980.Neighborhood.Example12.neighborhoodSystem
