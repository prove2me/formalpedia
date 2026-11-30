-- Prove2me | Theorems.hex_06.hex_03.Thm_Scott1980_Neighborhood_U_mem_union_UX
-- name    : Scott1980.Neighborhood.U_mem_union_UX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:27.398133+00:00
-- url     : https://prove2.me/theorems/06031b6b-7ec1-5c0c-b47e-4d2f8e0356e9
-- title:
--   Neighborhood: U mem union UX
-- statement:
--   The Neighborhood construction uses the U mem union UX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L118-L123
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L118-L123

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.U_mem_union_UX (n m : ℕ) : U.mem (UX n ∪ UX m) := by sorry
