-- Prove2me | Theorems.hex_25.hex_f4.Thm_Scott1980_Neighborhood_primrec_atomUCode
-- name    : Scott1980.Neighborhood.primrec_atomUCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:51.843515+00:00
-- url     : https://prove2.me/theorems/25f49052-17dc-4bc8-af48-1a3cb50e4220
-- title:
--   Neighborhood: primrec atom UCode
-- statement:
--   The Neighborhood construction uses the primrec atom UCode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L323-L325
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L323-L325

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_atomUCode : Nat.Primrec (fun t : ℕ => atomUCode P t.unpair.1 t.unpair.2) := by sorry
