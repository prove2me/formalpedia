-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.pfix_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:47:11.556132+00:00
-- url     : https://prove2.me/submissions/8d10fe33-1a4e-485c-956a-43cc6966222c

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_59.hex_63.Def_Scott1980_Neighborhood_Proposition54
import Theorems.hex_ba.hex_1e.Thm_P2M_Scott1980_Neighborhood_ApproximableMap_section__apply_bbf54a99a233
import Theorems.hex_ae.hex_2d.Thm_Scott1980_Neighborhood_ApproximableMap_pfix_apply
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (τ : ApproximableMap (prod V V) V) (x : V.Element) :
    τ.toElementMap (pair x ((pfix τ).toElementMap x)) = (pfix τ).toElementMap x := by
  rw [pfix_apply, ← section₂_apply, toElementMap_fixElement]
end Scott1980.Neighborhood.ApproximableMap
