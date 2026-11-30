-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise115.flat_empty_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:53:36.337121+00:00
-- url     : https://prove2.me/submissions/7edeed62-9f8c-44cf-bd38-844bdabce326

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : ¬ flat.mem (∅ : Set ℕ) := by
  rintro (h | ⟨n, h⟩)
  · exact Set.empty_ne_univ h
  · exact absurd h.symm (Set.singleton_ne_empty n)
end Scott1980.Neighborhood.Exercise115
