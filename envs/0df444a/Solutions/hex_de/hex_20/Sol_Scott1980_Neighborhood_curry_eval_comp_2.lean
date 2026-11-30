-- Prove2me | solution 2 for Scott1980.Neighborhood.curry_eval_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:28:24.782616+00:00
-- url     : https://prove2.me/submissions/cfce5b0f-4c66-480a-a755-3a40383bfe71

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Theorems.hex_0c.hex_00.Thm_Scott1980_Neighborhood_uncurry_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution (h : ApproximableMap V₀ (funSpace V₁ V₂)) :
    curry ((evalMap V₁ V₂).comp (paired (h.comp (proj₀ V₀ V₁)) (proj₁ V₀ V₁))) = h := by
  rw [← uncurry_eq, curry_uncurry]
end Scott1980.Neighborhood
