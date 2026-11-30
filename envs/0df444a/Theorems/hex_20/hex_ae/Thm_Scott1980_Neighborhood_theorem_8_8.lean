-- Prove2me | Theorems.hex_20.hex_ae.Thm_Scott1980_Neighborhood_theorem_8_8
-- name    : Scott1980.Neighborhood.theorem_8_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:17:11.593148+00:00
-- url     : https://prove2.me/theorems/20ae6132-b9d5-5cda-9cd2-057d67bd87b1
-- title:
--   Neighborhood: theorem 8 8
-- statement:
--   **First sentence of Theorem 8.8 (Scott 1981, PRG-19).** Scott's wording:
--   "The system `𝒰` is universal in the sense that, for every countable neighbourhood
--   system `𝒟`, we have `𝒟 ⊴ 𝒰`." This packages `theorem_8_8_a` as that relation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L369-L372
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L369-L372

import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Data.Countable.Defs
import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.theorem_8_8.{u} {α : Type u} (D : NeighborhoodSystem α)
    [Countable {S : Set α // D.mem S}] : D ⊴ U := by sorry
