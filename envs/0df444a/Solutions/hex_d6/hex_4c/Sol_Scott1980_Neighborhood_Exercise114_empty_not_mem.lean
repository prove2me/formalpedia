-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise114.empty_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:51:56.977792+00:00
-- url     : https://prove2.me/submissions/d510c60b-7f42-4e1e-bbc0-c53449f6668a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8b.hex_09.Def_Scott1980_Neighborhood_Exercise114

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise114
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise114
theorem _root_.solution : ¬ mem (∅ : Set ℕ) := by
  rintro (h | ⟨_, h⟩)
  · exact Set.empty_ne_univ h
  · exact Set.not_nonempty_empty h
end Scott1980.Neighborhood.Exercise114
