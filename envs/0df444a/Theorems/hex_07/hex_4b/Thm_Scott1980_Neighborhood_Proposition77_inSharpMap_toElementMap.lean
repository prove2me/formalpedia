-- Prove2me | Theorems.hex_07.hex_4b.Thm_Scott1980_Neighborhood_Proposition77_inSharpMap_toElementMap
-- name    : Scott1980.Neighborhood.Proposition77.inSharpMap_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:00.278789+00:00
-- url     : https://prove2.me/theorems/074bcf01-bf16-545e-83be-db9f8314289b
-- title:
--   Proposition77: in Sharp Map to Element Map
-- statement:
--   **`inSharpMap` really computes `inSharp`.** Its elementwise action is Scott's `λx. x^§`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L74-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L74-L93

import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.inSharpMap_toElementMap (x : D.Element) :
    (inSharpMap hD).toElementMap x = inSharp D hD x := by sorry
