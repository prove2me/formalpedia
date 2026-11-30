-- Prove2me | Theorems.hex_09.hex_d8.Thm_Scott1980_Neighborhood_Proposition77_pairSharpMap_toElementMap
-- name    : Scott1980.Neighborhood.Proposition77.pairSharpMap_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:37.561212+00:00
-- url     : https://prove2.me/theorems/09d8fbfb-a984-4fd2-92df-368a0d38067e
-- title:
--   Proposition77: pair Sharp Map to Element Map
-- statement:
--   **`pairSharpMap` really is Example 6.1's pairing:** `pair(x, y) ↦ ⟨x, y⟩^§` (`pairSharp`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L206-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L206-L222

import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.pairSharpMap_toElementMap (x y : (Dsharp D hD).Element) :
    (pairSharpMap hD).toElementMap (Scott1980.Neighborhood.pair x y) = pairSharp D hD x y := by sorry
