-- Prove2me | Theorems.hex_0b.hex_2f.Thm_Scott1980_Neighborhood_isRetraction_sumComb
-- name    : Scott1980.Neighborhood.isRetraction_sumComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:34:31.671211+00:00
-- url     : https://prove2.me/theorems/0b2fe109-d6fa-5685-b2d2-76b85696c929
-- title:
--   Neighborhood: is Retraction sum Comb
-- statement:
--   **Proposition 8.10, `+`-case, retraction half.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L360-L388
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L360-L388

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isRetraction_sumComb {a b : ApproximableMap U U} (ha : IsRetraction a)
    (hb : IsRetraction b) : IsRetraction (sumComb a b) := by sorry
