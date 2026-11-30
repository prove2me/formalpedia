-- Prove2me | Theorems.hex_08.hex_9b.Thm_Scott1980_Neighborhood_Example61_pairSharp_le_iff
-- name    : Scott1980.Neighborhood.Example61.pairSharp_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:00:53.609534+00:00
-- url     : https://prove2.me/theorems/089bf65b-528d-4aae-82ee-212f743b7875
-- title:
--   Example61: pair Sharp le iff
-- statement:
--   **Example 6.1 (Scott 1981, PRG-19).** `λx, y. ⟨x, y⟩` is an *isomorphic injection*:
--   `⟨x, y⟩ ⊑ ⟨x', y'⟩ ↔ x ⊑ x' ∧ y ⊑ y'`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example61.lean#L714-L730
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example61.lean#L714-L730

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Example61
variable {α : Type*}
variable (D : NeighborhoodSystem α) (hD : ∀ X, D.mem X → X.Nonempty)
include hD

theorem Scott1980.Neighborhood.Example61.pairSharp_le_iff {x x' y y' : (Dsharp D hD).Element} :
    pairSharp D hD x y ≤ pairSharp D hD x' y' ↔ x ≤ x' ∧ y ≤ y' := by sorry
