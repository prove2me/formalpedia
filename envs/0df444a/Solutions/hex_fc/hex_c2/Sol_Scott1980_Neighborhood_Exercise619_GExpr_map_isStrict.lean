-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.GExpr.map_isStrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:19.94556+00:00
-- url     : https://prove2.me/submissions/cc25c6bb-8b7e-4626-81ba-1f496c35b9f4

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_60.hex_21.Thm_Scott1980_Neighborhood_Exercise619_oplusMapTok_isStrict
import Theorems.hex_8b.hex_07.Thm_Scott1980_Neighborhood_Exercise619_otimesMapTok_isStrict
import Theorems.hex_0e.hex_30.Thm_Scott1980_Neighborhood_Exercise510_isStrict_idMap
import Theorems.hex_42.hex_9f.Thm_Scott1980_Neighborhood_Exercise619_prodMapTok_isStrict
import Theorems.hex_9c.hex_55.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_isStrict


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace GExpr
theorem _root_.solution : (T : GExpr) → {X Y : ScottSys} → (f : ApproximableMap X.sys Y.sys) →
    IsStrict f → IsStrict (T.map f)
  | .const _, _, _, _, _ => isStrict_idMap
  | .var, _, _, _, hf => hf
  | .sum a b, _, _, f, _ => sumMapTok_isStrict (a.map f) (b.map f)
  | .prod a b, _, _, f, hf => prodMapTok_isStrict (solution a f hf) (solution b f hf)
  | .oplus a b, _, _, f, _ => oplusMapTok_isStrict (a.map f) (b.map f)
  | .otimes a b, _, _, f, _ => otimesMapTok_isStrict (a.map f) (b.map f)
end GExpr
end Scott1980.Neighborhood.Exercise619
