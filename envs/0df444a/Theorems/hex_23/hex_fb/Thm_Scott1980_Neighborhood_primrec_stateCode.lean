-- Prove2me | Theorems.hex_23.hex_fb.Thm_Scott1980_Neighborhood_primrec_stateCode
-- name    : Scott1980.Neighborhood.primrec_stateCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:58:38.349625+00:00
-- url     : https://prove2.me/theorems/23fb9511-a727-58e6-8c5b-df508283adea
-- title:
--   Neighborhood: primrec state Code
-- statement:
--   The Neighborhood construction uses the primrec state Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L170-L171
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L170-L171

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_stateCode : Nat.Primrec stateCode := by sorry
