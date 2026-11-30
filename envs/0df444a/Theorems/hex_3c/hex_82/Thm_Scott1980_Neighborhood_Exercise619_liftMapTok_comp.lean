-- Prove2me | Theorems.hex_3c.hex_82.Thm_Scott1980_Neighborhood_Exercise619_liftMapTok_comp
-- name    : Scott1980.Neighborhood.Exercise619.liftMapTok_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:25.728699+00:00
-- url     : https://prove2.me/theorems/3c82cf15-0145-5e09-ab88-88ccef2b59c0
-- title:
--   Exercise619: lift Map Tok comp
-- statement:
--   **`(g ∘ f)_⊥ = g_⊥ ∘ f_⊥`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L291-L308
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L291-L308

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {A B C : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.liftMapTok_comp (f : ApproximableMap A.sys B.sys) (g : ApproximableMap B.sys C.sys) :
    liftMapTok (g.comp f) = (liftMapTok g).comp (liftMapTok f) := by sorry
