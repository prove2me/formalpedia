-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise507.uncurry_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:12.01345+00:00
-- url     : https://prove2.me/submissions/8f5ebf32-bd03-4334-902d-f51b0e9c23c1

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_5d.hex_30.Thm_Scott1980_Neighborhood_evalMap_apply
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired
import Theorems.hex_0c.hex_00.Thm_Scott1980_Neighborhood_uncurry_eq


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}
namespace Scott1980.Neighborhood.Exercise507
theorem _root_.solution (h : ApproximableMap V₀ (funSpace V₁ V₂))
    (x : V₀.Element) (y : V₁.Element) :
    (uncurry h).toElementMap (pair x y) =
      (toApproxMap (h.toElementMap x)).toElementMap y := by
  rw [uncurry_eq, toElementMap_comp, toElementMap_paired, toElementMap_comp,
    toElementMap_proj₀, toElementMap_proj₁, fst_pair, snd_pair, evalMap_apply]
end Scott1980.Neighborhood.Exercise507
