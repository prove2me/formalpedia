-- Prove2me | solution 1 for Scott1980.Neighborhood.exists_corresponds_of_generatedBy_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:23.999459+00:00
-- url     : https://prove2.me/submissions/332b4ff9-6fc1-48e4-9232-770efe58625a

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
import Theorems.hex_b5.hex_20.Thm_Scott1980_Neighborhood_generatedBy_iff_exists_evalSet


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set ℕ} (hX : GeneratedBy generator X) :
    ∃ Y, Corresponds X Y := by
  obtain ⟨φ, hφ⟩ := generatedBy_iff_exists_evalSet.mp hX
  exact ⟨evalSet' φ, φ, hφ, rfl⟩
end Scott1980.Neighborhood
