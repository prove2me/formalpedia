-- Prove2me | Theorems.hex_15.hex_c1.Thm_Scott1980_Neighborhood_finitaryProjection_arrowComb
-- name    : Scott1980.Neighborhood.finitaryProjection_arrowComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:56.287114+00:00
-- url     : https://prove2.me/theorems/15c1057f-5a66-508a-83c2-68c3efbb2c3e
-- title:
--   Neighborhood: finitary Projection arrow Comb
-- statement:
--   **Proposition 8.10(b), `→`-case, in full.** `a, b` finitary projections `⟹` `a → b` is a
--   finitary projection, and its fixed-point set is order-isomorphic to `D_a → D_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L544-L546
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L544-L546

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
variable (a b : ApproximableMap U U)

theorem Scott1980.Neighborhood.finitaryProjection_arrowComb (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitaryProjection (arrowComb a b) := by sorry
