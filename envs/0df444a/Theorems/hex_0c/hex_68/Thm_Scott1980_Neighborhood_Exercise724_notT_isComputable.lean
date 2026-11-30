-- Prove2me | Theorems.hex_0c.hex_68.Thm_Scott1980_Neighborhood_Exercise724_notT_isComputable
-- name    : Scott1980.Neighborhood.Exercise724.notT_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:25:43.551203+00:00
-- url     : https://prove2.me/theorems/0c6866f8-28f4-4d16-b5cd-04e8d1a759bc
-- title:
--   Exercise724: not T is Computable
-- statement:
--   **`notT` is a computable map** (relative to `Tpres` on both sides): its neighbourhood relation
--   `notFn (Xₙ) ⊆ Xₘ` reduces, via `notFn_Tenum`, to the *decidable* `Tpres`-inclusion relation
--   `X_{notCode (min n 2)} ⊆ Xₘ`, hence is recursively decidable — a fortiori r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1196-L1209
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1196-L1209

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)

theorem Scott1980.Neighborhood.Exercise724.notT_isComputable : IsComputableMap Tpres Tpres notT := by sorry
