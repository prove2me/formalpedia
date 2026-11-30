-- Prove2me | Theorems.hex_1b.hex_3b.Thm_Scott1980_Neighborhood_mem_decodeQPairList_appendCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_appendCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:18.119624+00:00
-- url     : https://prove2.me/theorems/1b3bac2a-3fd4-5fef-881a-ef9a08966ced
-- title:
--   Neighborhood: mem decode QPair List append Code
-- statement:
--   The Neighborhood construction uses the mem decode QPair List append Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L82-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L82-L91

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.mem_decodeQPairList_appendCode (c1 c2 : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (appendCode c1 c2) ↔ p ∈ decodeQPairList c1 ∨ p ∈ decodeQPairList c2 := by sorry
