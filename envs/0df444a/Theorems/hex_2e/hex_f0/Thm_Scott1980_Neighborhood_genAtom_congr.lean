-- Prove2me | Theorems.hex_2e.hex_f0.Thm_Scott1980_Neighborhood_genAtom_congr
-- name    : Scott1980.Neighborhood.genAtom_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:42.44684+00:00
-- url     : https://prove2.me/theorems/2ef0e04d-16ed-532f-853f-7af979a9b8eb
-- title:
--   Neighborhood: gen Atom congr
-- statement:
--   Extending/changing `δ` at or beyond position `n` does not change `genAtom Z M δ n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L127-L135
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L127-L135

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.genAtom_congr {β : Type*} (Z : ℕ → Set β) (M : Set β) {δ δ' : ℕ → Bool} {n : ℕ}
    (h : ∀ i < n, δ i = δ' i) : genAtom Z M δ n = genAtom Z M δ' n := by sorry
