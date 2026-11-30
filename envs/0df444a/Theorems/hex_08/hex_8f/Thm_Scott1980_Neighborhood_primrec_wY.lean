-- Prove2me | Theorems.hex_08.hex_8f.Thm_Scott1980_Neighborhood_primrec_wY
-- name    : Scott1980.Neighborhood.primrec_wY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:32.025852+00:00
-- url     : https://prove2.me/theorems/088fefb7-e6b3-5671-bce5-5765dd07ce99
-- title:
--   Neighborhood: primrec w Y
-- statement:
--   The Neighborhood construction uses the primrec w Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L164-L164
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L164-L164

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_wY : Nat.Primrec wY := by sorry
