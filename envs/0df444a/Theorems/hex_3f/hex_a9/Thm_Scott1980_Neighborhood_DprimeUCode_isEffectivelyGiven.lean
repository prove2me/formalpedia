-- Prove2me | Theorems.hex_3f.hex_a9.Thm_Scott1980_Neighborhood_DprimeUCode_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.DprimeUCode_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:22:30.454817+00:00
-- url     : https://prove2.me/theorems/3fa91440-38b0-4e30-8e9b-98b5f9f32587
-- title:
--   Neighborhood: Dprime UCode is Effectively Given
-- statement:
--   **Theorem 8.8(b)(vii)(3), full statement.** `D''` is effectively given, `D ≅ᴰ D''`, and
--   `D'' ◁ U`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88e.lean#L541-L542
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88e.lean#L541-L542

import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DprimeUCode_isEffectivelyGiven : (DprimeUCode P).IsEffectivelyGiven := by sorry
