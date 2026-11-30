-- Prove2me | Theorems.hex_1b.hex_5f.Thm_Scott1980_Neighborhood_Exercise629_iprod_mem_iprodNbhd
-- name    : Scott1980.Neighborhood.Exercise629.iprod_mem_iprodNbhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:14.588273+00:00
-- url     : https://prove2.me/theorems/1b5f3605-0cea-5b78-a698-14098654f475
-- title:
--   Exercise629: iprod mem iprod Nbhd
-- statement:
--   The Exercise629 construction uses the iprod mem iprod Nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L136-L138
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L136-L138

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
variable [Nonempty ι]

theorem Scott1980.Neighborhood.Exercise629.iprod_mem_iprodNbhd {X : ∀ i, Set (α i)} (hX : ∀ i, (D i).mem (X i))
    (hXf : FinSupp D X) : (iprod D).mem (iprodNbhd X) := by sorry
