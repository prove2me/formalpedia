-- Prove2me | Theorems.hex_1d.hex_8f.Thm_Scott1980_Neighborhood_Exercise629_injI_nonempty
-- name    : Scott1980.Neighborhood.Exercise629.injI_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:23.695235+00:00
-- url     : https://prove2.me/theorems/1d8f8c99-cdd6-5ef2-9611-3e74f51d627e
-- title:
--   Exercise629: inj I nonempty
-- statement:
--   The Exercise629 construction uses the inj I nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L391-L392
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L391-L392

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

theorem Scott1980.Neighborhood.Exercise629.injI_nonempty {i : ι} {X : Set (α i)} (hX : X.Nonempty) : (injI i X).Nonempty := by sorry
