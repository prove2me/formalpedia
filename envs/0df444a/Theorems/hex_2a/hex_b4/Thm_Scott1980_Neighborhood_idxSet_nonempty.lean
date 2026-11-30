-- Prove2me | Theorems.hex_2a.hex_b4.Thm_Scott1980_Neighborhood_idxSet_nonempty
-- name    : Scott1980.Neighborhood.idxSet_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:42:43.363672+00:00
-- url     : https://prove2.me/theorems/2ab49b3c-1c91-5f52-9479-93445ae9d44f
-- title:
--   Neighborhood: idx Set nonempty
-- statement:
--   The Neighborhood construction uses the idx Set nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L73-L73
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L73-L73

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

theorem Scott1980.Neighborhood.idxSet_nonempty (n : ℕ) : (idxSet e n).Nonempty := by sorry
