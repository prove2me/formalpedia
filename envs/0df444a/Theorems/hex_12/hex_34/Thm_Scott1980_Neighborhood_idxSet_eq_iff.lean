-- Prove2me | Theorems.hex_12.hex_34.Thm_Scott1980_Neighborhood_idxSet_eq_iff
-- name    : Scott1980.Neighborhood.idxSet_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:51.678081+00:00
-- url     : https://prove2.me/theorems/12348ca6-b509-51ea-ba93-2538a251b19e
-- title:
--   Neighborhood: idx Set eq iff
-- statement:
--   The Neighborhood construction uses the idx Set eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L80-L83
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L80-L83

import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Data.Countable.Defs
import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (e : ℕ → Set α)

theorem Scott1980.Neighborhood.idxSet_eq_iff (i j : ℕ) : idxSet e i = idxSet e j ↔ e i = e j := by sorry
