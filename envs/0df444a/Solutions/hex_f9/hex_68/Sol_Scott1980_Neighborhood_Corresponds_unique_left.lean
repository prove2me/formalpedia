-- Prove2me | solution 1 for Scott1980.Neighborhood.Corresponds.unique_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:01.54202+00:00
-- url     : https://prove2.me/submissions/2e75f396-3292-47f7-b631-60d572bc60c6

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
namespace Corresponds
theorem _root_.solution {X₁ X₂ : Set ℕ} {Y : Set (ℕ → Bool)}
    (h1 : Corresponds X₁ Y) (h2 : Corresponds X₂ Y) : X₁ = X₂ := by
  obtain ⟨φ, hφX, hφY⟩ := h1
  obtain ⟨ψ, hψX, hψY⟩ := h2
  have hse : SemanticEquiv φ ψ := semanticEquiv_iff_evalSet'_eq.mpr (hφY.trans hψY.symm)
  rw [← hφX, ← hψX, semanticEquiv_iff_evalSet_eq.mp hse]
end Corresponds
end Scott1980.Neighborhood
