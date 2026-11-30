-- Prove2me | solution 1 for Scott1980.Neighborhood.toElementMap_prodMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:11:05.367911+00:00
-- url     : https://prove2.me/submissions/6f82b266-4d9d-4120-a075-b6016e2663df

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
namespace Scott1980.Neighborhood
theorem _root_.solution (f : ApproximableMap V₀ V₀') (g : ApproximableMap V₁ V₁')
    (w : (prod V₀ V₁).Element) :
    (prodMap f g).toElementMap w = pair (f.toElementMap w.fst) (g.toElementMap w.snd) := by
  rw [prodMap, toElementMap_paired, toElementMap_comp, toElementMap_comp, toElementMap_proj₀,
    toElementMap_proj₁]
end Scott1980.Neighborhood
