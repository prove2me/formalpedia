-- Prove2me | Theorems.hex_20.hex_60.Thm_Scott1980_Neighborhood_isRetraction_aSharp
-- name    : Scott1980.Neighborhood.isRetraction_aSharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:53:53.220191+00:00
-- url     : https://prove2.me/theorems/206059e5-ef8b-5e18-a67d-9369550f55e0
-- title:
--   Neighborhood: is Retraction a Sharp
-- statement:
--   **Exercise 8.21(b)(3).** Idempotence of `aSharpInner a` transports through the projection pair
--   `iSharp`/`jSharp` to idempotence of `aSharp a` itself — exactly `Proposition810.lean`'s
--   `isRetraction_prodComb`/`isRetraction_arrowComb` recipe (`toElementMap_of_comp_eq_idMap` +
--   `toElementMap_idem_of_isRetraction`), conjugated through `jSharp_comp_iSharp` instead of
--   `jTimes_comp_iTimes`/`jArrow_comp_iArrow`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L468-L474
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L468-L474

import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example61 Proposition77 Exercise717 Exercise510
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem Scott1980.Neighborhood.isRetraction_aSharp {a : ApproximableMap U U} (ha2 : IsRetraction (aSharpInner a)) :
    IsRetraction (aSharp a) := by sorry
