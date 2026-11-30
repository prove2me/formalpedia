-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.GExpr.map_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:34.956714+00:00
-- url     : https://prove2.me/submissions/ac0a942a-a571-464d-a148-d9a6044415a2

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_4e.hex_b2.Thm_Scott1980_Neighborhood_Exercise619_oplusMapTok_comp
import Theorems.hex_4c.hex_79.Thm_Scott1980_Neighborhood_Exercise619_otimesMapTok_comp
import Theorems.hex_fc.hex_c2.Thm_Scott1980_Neighborhood_Exercise619_GExpr_map_isStrict
import Theorems.hex_a3.hex_14.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_comp
import Theorems.hex_c4.hex_b6.Thm_Scott1980_Neighborhood_Exercise619_FExpr_map_isStrict
import Theorems.hex_be.hex_ca.Thm_Scott1980_Neighborhood_Exercise619_prodMapTok_comp
import Theorems.hex_3b.hex_b5.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_comp
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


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
theorem _root_.solution : (T : GExpr) → {X Y Z : ScottSys} → (f : ApproximableMap X.sys Y.sys) →
    {g : ApproximableMap Y.sys Z.sys} → IsStrict g → T.map (g.comp f) = (T.map g).comp (T.map f)
  | .const D, _, _, _, _, _, _ => (idMap_comp (idMap D.sys)).symm
  | .var, _, _, _, _, _, _ => rfl
  | .sum a b, _, _, _, f, g, hg => by
      show sumMapTok (a.map (g.comp f)) (b.map (g.comp f))
          = (sumMapTok (a.map g) (b.map g)).comp (sumMapTok (a.map f) (b.map f))
      rw [solution a f hg, solution b f hg]
      · exact sumMapTok_comp _ _ _ _
  | .prod a b, _, _, _, f, g, hg => by
      show prodMapTok (a.map (g.comp f)) (b.map (g.comp f))
          = (prodMapTok (a.map g) (b.map g)).comp (prodMapTok (a.map f) (b.map f))
      rw [solution a f hg, solution b f hg]
      · exact prodMapTok_comp _ _ _ _
  | .oplus a b, _, _, _, f, g, hg => by
      show oplusMapTok (a.map (g.comp f)) (b.map (g.comp f))
          = (oplusMapTok (a.map g) (b.map g)).comp (oplusMapTok (a.map f) (b.map f))
      rw [solution a f hg, solution b f hg]
      · exact oplusMapTok_comp _ _ (a.map_isStrict g hg) (b.map_isStrict g hg)
  | .otimes a b, _, _, _, f, g, hg => by
      show otimesMapTok (a.map (g.comp f)) (b.map (g.comp f))
          = (otimesMapTok (a.map g) (b.map g)).comp (otimesMapTok (a.map f) (b.map f))
      rw [solution a f hg, solution b f hg]
      · exact otimesMapTok_comp _ _ (a.map_isStrict g hg) (b.map_isStrict g hg)
end GExpr
end Scott1980.Neighborhood.Exercise619
