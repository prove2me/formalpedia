-- Prove2me | solution 1 for Scott1980.Neighborhood.Counterexample712C.hasTop_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:33.799333+00:00
-- url     : https://prove2.me/submissions/e941fdaa-dc18-4d53-85a8-a2ad182207c8

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.Counterexample712C
open NeighborhoodSystem
variable {γ δ : Type*}
namespace Scott1980.Neighborhood.Counterexample712C
theorem _root_.solution {D : NeighborhoodSystem γ} {D' : NeighborhoodSystem δ}
    (e : D.Element ≃o D'.Element) (h : HasTop D') : HasTop D := by
  obtain ⟨t, ht⟩ := h
  refine ⟨e.symm t, fun x => ?_⟩
  rw [← e.le_iff_le, e.apply_symm_apply]
  exact ht (e x)
end Scott1980.Neighborhood.Counterexample712C
