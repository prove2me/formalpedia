-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.continuous_toElementMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:05:00.73376+00:00
-- url     : https://prove2.me/submissions/85ccf35b-e069-49d0-a462-3bc770e689ea

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
universe u
variable {α : Type u} {β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V₀ V₁) :
    Continuous (fun x => f.toElementMap x) := by
  rw [continuous_def]
  intro U hU
  show V₀.IsOpenFilter _
  intro x hx
  obtain ⟨Y, hY, hYU⟩ := hU (f.toElementMap x) hx
  obtain ⟨X, hxX, hrel⟩ := hY
  exact ⟨X, hxX, fun x' hx' => hYU ⟨X, hx', hrel⟩⟩
end Scott1980.Neighborhood.ApproximableMap
