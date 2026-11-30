-- Prove2me | Theorems.hex_0e.hex_57.Thm_Scott1980_Neighborhood_gMap_mono
-- name    : Scott1980.Neighborhood.gMap_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:53:09.778398+00:00
-- url     : https://prove2.me/theorems/0e573c2e-6747-40db-9b8f-922a8d7ffe3e
-- title:
--   Neighborhood: g Map mono
-- statement:
--   **`gMap` is monotone in `u`, `v`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L128-L133
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L128-L133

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

theorem Scott1980.Neighborhood.gMap_mono (hD : ∀ X, D.mem X → X.Nonempty)
    {u u' : ApproximableMap D E} {v v' : ApproximableMap (prod E E) E}
    (hu : u ≤ u') (hv : v ≤ v') : gMap u v hD ≤ gMap u' v' hD := by sorry
