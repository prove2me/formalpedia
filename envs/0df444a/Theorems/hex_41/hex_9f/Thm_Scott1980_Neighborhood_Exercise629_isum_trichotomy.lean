-- Prove2me | Theorems.hex_41.hex_9f.Thm_Scott1980_Neighborhood_Exercise629_isum_trichotomy
-- name    : Scott1980.Neighborhood.Exercise629.isum_trichotomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:25.755297+00:00
-- url     : https://prove2.me/theorems/419f4828-0d3b-5463-a24e-940245f74e16
-- title:
--   Exercise629: isum trichotomy
-- statement:
--   **Exercise 6.29 — sum trichotomy.** Every element of `∑_i D_i` either reaches into some summand
--   or is the basepoint `⊥`. (Prop-level and genuinely classical: the case split is excluded middle on
--   whether `z` reaches a summand, so this depends on `Classical.choice`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L468-L477
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L468-L477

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

theorem Scott1980.Neighborhood.Exercise629.isum_trichotomy {hne : ∀ i, ∀ X : Set (α i), (D i).mem X → X.Nonempty}
    (z : (isum D hne).Element) :
    (∃ i, ∃ X : Set (α i), (D i).mem X ∧ z.mem (injI i X)) ∨
      (∀ W, z.mem W → W = (isum D hne).master) := by sorry
