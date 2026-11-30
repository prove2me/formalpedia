-- Prove2me | Theorems.hex_36.hex_7e.Thm_Scott1980_Neighborhood_isFinitary_aSharp
-- name    : Scott1980.Neighborhood.isFinitary_aSharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:08.430511+00:00
-- url     : https://prove2.me/theorems/367edebf-54a0-529b-84b7-91b4e2c7a1b8
-- title:
--   Neighborhood: is Finitary a Sharp
-- statement:
--   **`a§` is finitary whenever `a` is a finitary projection.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L627-L630
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L627-L630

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

theorem Scott1980.Neighborhood.isFinitary_aSharp {a : ApproximableMap U U} (ha : IsFinitaryProjection a) :
    IsFinitary (aSharp a) := by sorry
