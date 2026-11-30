-- Prove2me | Theorems.hex_3b.hex_09.Thm_Scott1980_Neighborhood_primrec_atomUCodeState
-- name    : Scott1980.Neighborhood.primrec_atomUCodeState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:56:27.098278+00:00
-- url     : https://prove2.me/theorems/3b09b1c4-ad91-5af5-8120-bab3570bb607
-- title:
--   Neighborhood: primrec atom UCode State
-- statement:
--   The Neighborhood construction uses the primrec atom UCode State property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L303-L304
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L303-L304

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_atomUCodeState : Nat.Primrec (atomUCodeState P) := by sorry
