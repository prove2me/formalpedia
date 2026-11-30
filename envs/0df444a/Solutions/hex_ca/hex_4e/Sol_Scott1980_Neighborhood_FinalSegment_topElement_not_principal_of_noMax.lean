-- Prove2me | solution 1 for Scott1980.Neighborhood.FinalSegment.topElement_not_principal_of_noMax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:07:33.404671+00:00
-- url     : https://prove2.me/submissions/f98a7d1d-cfa7-4ae7-a98d-100925b84b9d

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Definitions.hex_fc.hex_6d.Def_Scott1980_Neighborhood_Exercise125

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.FinalSegment
open NeighborhoodSystem
variable {Δ : Type*} [LinearOrder Δ] [Nonempty Δ]
variable [WellFoundedLT Δ]
omit [WellFoundedLT Δ]
namespace Scott1980.Neighborhood.FinalSegment
theorem _root_.solution (hnomax : ∀ a : Δ, ∃ b, a < b) (a : Δ) :
    topElement ≠ (finalSegmentSystem Δ).principal (Ici_mem a) := by
  intro h
  obtain ⟨b, hab⟩ := hnomax a
  have hmem : ((finalSegmentSystem Δ).principal (Ici_mem a)).mem (Set.Ici b) := by
    rw [← h]; exact Ici_mem b
  have hsub : Set.Ici a ⊆ Set.Ici b := hmem.2
  exact absurd (Set.Ici_subset_Ici.mp hsub) (not_le.mpr hab)
end Scott1980.Neighborhood.FinalSegment
