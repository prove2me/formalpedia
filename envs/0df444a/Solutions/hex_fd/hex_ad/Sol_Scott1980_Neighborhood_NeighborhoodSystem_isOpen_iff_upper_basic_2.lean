-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.isOpen_iff_upper_basic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:54.509252+00:00
-- url     : https://prove2.me/submissions/3f758fbb-f015-49b7-97ba-b666ee382ffa

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Theorems.hex_ae.hex_22.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isOpen_isUpperSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (U : Set V.Element) :
    IsOpen U ↔
      (∀ ⦃x y : V.Element⦄, x ∈ U → x ≤ y → y ∈ U) ∧
        (∀ x ∈ U, ∃ X, x.mem X ∧ V.basicOpen X ⊆ U) := by
  constructor
  · intro hU
    exact ⟨V.isOpen_isUpperSet hU, hU⟩
  · rintro ⟨_, h2⟩
    exact h2
end Scott1980.Neighborhood.NeighborhoodSystem
