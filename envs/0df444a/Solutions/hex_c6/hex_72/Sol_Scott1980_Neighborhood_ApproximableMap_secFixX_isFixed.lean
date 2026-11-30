-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.secFixX_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:43:56.068839+00:00
-- url     : https://prove2.me/submissions/cfd7f812-d4f7-4e08-884c-3b6ba794cb50

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_0e.hex_ef.Def_Scott1980_Neighborhood_Proposition53
import Theorems.hex_24.hex_8f.Thm_Scott1980_Neighborhood_ApproximableMap_sectionX_apply
import Theorems.hex_a3.hex_f0.Thm_Scott1980_Neighborhood_ApproximableMap_secFixX_apply
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (τ : ApproximableMap (prod V₀ V₁) V₀) (y : V₁.Element) :
    τ.toElementMap (pair ((secFixX τ).toElementMap y) y) = (secFixX τ).toElementMap y := by
  rw [secFixX_apply, ← sectionX_apply, toElementMap_fixElement]
end Scott1980.Neighborhood.ApproximableMap
