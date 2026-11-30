-- Prove2me | solution 1 for Scott1980.Neighborhood.Example12.neighborhoodSystem.eq_bot_of_le_elemZero_of_le_elemOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:49:35.88614+00:00
-- url     : https://prove2.me/submissions/c499e787-0f1f-4bea-8547-e0c6d076a406

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Theorems.hex_9b.hex_0e.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_element_classification
import Theorems.hex_0c.hex_a9.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_not_elemZero_le_elemOne
import Theorems.hex_f6.hex_fa.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_not_elemOne_le_elemZero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example12.neighborhoodSystem
theorem _root_.solution {a : neighborhoodSystem.Element}
    (h0 : a ≤ elemZero) (h1 : a ≤ elemOne) : a = bot := by
  rcases element_classification a with rfl | rfl | rfl
  · rfl
  · exact absurd h1 not_elemZero_le_elemOne
  · exact absurd h0 not_elemOne_le_elemZero
end Scott1980.Neighborhood.Example12.neighborhoodSystem
