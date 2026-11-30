-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.FExpr.map_isStrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:16.316261+00:00
-- url     : https://prove2.me/submissions/48ec810c-6678-4e8c-af96-c1109dcfe845

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Theorems.hex_9c.hex_55.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_isStrict
import Theorems.hex_42.hex_9f.Thm_Scott1980_Neighborhood_Exercise619_prodMapTok_isStrict
import Theorems.hex_0e.hex_30.Thm_Scott1980_Neighborhood_Exercise510_isStrict_idMap


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace FExpr
theorem _root_.solution : (T : FExpr) → {X Y : ScottSys} → (f : ApproximableMap X.sys Y.sys) →
    IsStrict f → IsStrict (T.map f)
  | .const _, _, _, _, _ => isStrict_idMap
  | .var, _, _, _, hf => hf
  | .sum T₀ T₁, _, _, f, _ => sumMapTok_isStrict (T₀.map f) (T₁.map f)
  | .prod T₀ T₁, _, _, f, hf =>
      prodMapTok_isStrict (solution T₀ f hf) (solution T₁ f hf)
end FExpr
end Scott1980.Neighborhood.Exercise619
