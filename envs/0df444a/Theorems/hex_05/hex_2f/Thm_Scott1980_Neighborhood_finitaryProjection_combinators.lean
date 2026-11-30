-- Prove2me | Theorems.hex_05.hex_2f.Thm_Scott1980_Neighborhood_finitaryProjection_combinators
-- name    : Scott1980.Neighborhood.finitaryProjection_combinators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:11.722262+00:00
-- url     : https://prove2.me/theorems/052f69d8-e967-438f-8991-d3e0bf5534ae
-- title:
--   Neighborhood: finitary Projection combinators
-- statement:
--   **Proposition 8.10(b) (Scott 1981, PRG-19), in full.** If `a, b : 𝒰 → 𝒰` are finitary
--   projections, then so are `a+b`, `a×b`, `a→b`, with `D_{a+b} ≅ D_a+D_b`, `D_{a×b} ≅ D_a×D_b`,
--   `D_{a→b} ≅ (D_a→D_b)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L555-L560
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L555-L560

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}

theorem Scott1980.Neighborhood.finitaryProjection_combinators {a b : ApproximableMap U U}
    (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitaryProjection (sumComb a b) ∧ IsFinitaryProjection (prodComb a b) ∧
      IsFinitaryProjection (arrowComb a b) := by sorry
