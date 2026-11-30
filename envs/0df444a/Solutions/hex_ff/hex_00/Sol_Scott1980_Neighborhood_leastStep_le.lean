-- Prove2me | solution 1 for Scott1980.Neighborhood.leastStep_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:02:11.110576+00:00
-- url     : https://prove2.me/submissions/468700ee-ee47-4865-8fd1-a6676e8fc508

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_69.hex_d1.Def_Scott1980_Neighborhood_Exercise321
import Theorems.hex_39.hex_7c.Thm_Scott1980_Neighborhood_leastMap_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {Y : Set α} {Z : Set β} (hY : V₀.mem Y) (hZ : V₁.mem Z)
    {f : ApproximableMap V₀ V₁} (hf : f ∈ step Y Z) : leastStep Y Z hY hZ ≤ f := by
  apply leastMap_le
  rw [stepFun_singleton]; exact hf
end Scott1980.Neighborhood
