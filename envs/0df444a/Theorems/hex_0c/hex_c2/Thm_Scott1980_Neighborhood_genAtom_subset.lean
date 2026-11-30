-- Prove2me | Theorems.hex_0c.hex_c2.Thm_Scott1980_Neighborhood_genAtom_subset
-- name    : Scott1980.Neighborhood.genAtom_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:45.065681+00:00
-- url     : https://prove2.me/theorems/0cc2d4fe-30e0-4ef7-8615-acacbd09d029
-- title:
--   Neighborhood: gen Atom subset
-- statement:
--   The Neighborhood construction uses the gen Atom subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L120-L124
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L120-L124

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.genAtom_subset {β : Type*} (Z : ℕ → Set β) (M : Set β) (δ : ℕ → Bool) (n : ℕ) :
    genAtom Z M δ n ⊆ M := by sorry
