-- Prove2me | Theorems.hex_1d.hex_b6.Thm_Scott1980_Neighborhood_Theorem614_strict_rel_master
-- name    : Scott1980.Neighborhood.Theorem614.strict_rel_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:34:11.31513+00:00
-- url     : https://prove2.me/theorems/1db6fba1-2bab-5b25-9492-1919ba2f3138
-- title:
--   Theorem614: strict rel master
-- statement:
--   For a strict map `g`, `g(⊥) = ⊥` relationally: `g` sends `Δ` only to `Δ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L465-L468
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L465-L468

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}

theorem Scott1980.Neighborhood.Theorem614.strict_rel_master {β₀ β₁ : Type w} {V₀ : NeighborhoodSystem β₀}
    {V₁ : NeighborhoodSystem β₁} {g : ApproximableMap V₀ V₁} (hg : IsStrict g) {Z : Set β₁} :
    g.rel V₀.master Z ↔ Z = V₁.master := by sorry
