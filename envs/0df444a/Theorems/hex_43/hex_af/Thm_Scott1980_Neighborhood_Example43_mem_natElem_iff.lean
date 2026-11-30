-- Prove2me | Theorems.hex_43.hex_af.Thm_Scott1980_Neighborhood_Example43_mem_natElem_iff
-- name    : Scott1980.Neighborhood.Example43.mem_natElem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:09:43.556357+00:00
-- url     : https://prove2.me/theorems/43af97c8-1185-5c76-a36d-f66a06aae7a3
-- title:
--   Example43: mem nat Elem iff
-- statement:
--   A neighbourhood belongs to `n̂` iff it is `ℕ` (the master) or the singleton `{n}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L107-L119
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L107-L119

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.mem_natElem_iff {n : ℕ} {Y : Set ℕ} :
    (natElem n).mem Y ↔ Y = Set.univ ∨ Y = {n} := by sorry
