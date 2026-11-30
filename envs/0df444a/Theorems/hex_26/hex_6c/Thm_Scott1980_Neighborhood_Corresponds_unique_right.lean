-- Prove2me | Theorems.hex_26.hex_6c.Thm_Scott1980_Neighborhood_Corresponds_unique_right
-- name    : Scott1980.Neighborhood.Corresponds.unique_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:25:12.015265+00:00
-- url     : https://prove2.me/theorems/266c2b7d-317d-5bfd-a7d6-979f194e0d21
-- title:
--   Corresponds: unique right
-- statement:
--   The Corresponds construction uses the unique right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L297-L302
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L297-L302

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Corresponds.unique_right {X : Set ℕ} {Y₁ Y₂ : Set (ℕ → Bool)}
    (h1 : Corresponds X Y₁) (h2 : Corresponds X Y₂) : Y₁ = Y₂ := by sorry
