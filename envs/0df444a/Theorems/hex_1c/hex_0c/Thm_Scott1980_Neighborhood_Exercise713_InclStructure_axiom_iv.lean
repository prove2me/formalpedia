-- Prove2me | Theorems.hex_1c.hex_0c.Thm_Scott1980_Neighborhood_Exercise713_InclStructure_axiom_iv
-- name    : Scott1980.Neighborhood.Exercise713.InclStructure.axiom_iv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:39.181151+00:00
-- url     : https://prove2.me/theorems/1c0c9153-34f8-5381-9f7d-ac0eca7a0709
-- title:
--   Incl Structure: axiom iv
-- statement:
--   **Axiom (iv).** Consistent pairs have a meet.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L122-L123
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L122-L123

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)

theorem Scott1980.Neighborhood.Exercise713.InclStructure.axiom_iv (n m : ℕ) (h : I.CONS n m) : ∃ k, I.MEET n m k := by sorry
