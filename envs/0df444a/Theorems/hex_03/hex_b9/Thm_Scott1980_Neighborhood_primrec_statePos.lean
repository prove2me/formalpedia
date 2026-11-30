-- Prove2me | Theorems.hex_03.hex_b9.Thm_Scott1980_Neighborhood_primrec_statePos
-- name    : Scott1980.Neighborhood.primrec_statePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:58:20.500634+00:00
-- url     : https://prove2.me/theorems/03b95e0f-59bf-5f2e-83d5-30ec5b81d2e7
-- title:
--   Neighborhood: primrec state Pos
-- statement:
--   The Neighborhood construction uses the primrec state Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L167-L167
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L167-L167

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_statePos : Nat.Primrec statePos := by sorry
