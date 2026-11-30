-- Prove2me | Theorems.hex_1c.hex_92.Thm_Scott1980_Neighborhood_Exercise629_injI_inter_ne
-- name    : Scott1980.Neighborhood.Exercise629.injI_inter_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:20.313281+00:00
-- url     : https://prove2.me/theorems/1c922080-04ed-5302-9558-89626ae8ccb6
-- title:
--   Exercise629: inj I inter ne
-- statement:
--   The Exercise629 construction uses the inj I inter ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L414-L419
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L414-L419

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Basic
import Definitions.hex_57.hex_7c.Def_Scott1980_Neighborhood_Exercise629
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Exercise629
universe u v
variable {ι : Type u} {α : ι → Type v}
variable {D : ∀ i, NeighborhoodSystem (α i)}

theorem Scott1980.Neighborhood.Exercise629.injI_inter_ne {i j : ι} (h : i ≠ j) (X : Set (α i)) (Y : Set (α j)) :
    injI i X ∩ injI j Y = ∅ := by sorry
