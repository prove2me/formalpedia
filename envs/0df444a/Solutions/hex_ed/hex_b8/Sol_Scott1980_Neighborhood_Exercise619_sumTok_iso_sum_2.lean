-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.sumTok_iso_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:43:50.233402+00:00
-- url     : https://prove2.me/submissions/72d1007b-8980-4178-ba67-57a64ee36a9e

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution : sumTok D₀ D₁ h₀ h₁ ≅ᴰ sum D₀ D₁ h₀ h₁ := ⟨sumTokEquiv⟩
end Scott1980.Neighborhood.Exercise619
