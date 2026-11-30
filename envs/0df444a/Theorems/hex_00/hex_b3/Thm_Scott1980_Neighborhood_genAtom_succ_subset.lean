-- Prove2me | Theorems.hex_00.hex_b3.Thm_Scott1980_Neighborhood_genAtom_succ_subset
-- name    : Scott1980.Neighborhood.genAtom_succ_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:17.208934+00:00
-- url     : https://prove2.me/theorems/00b376f0-5b2b-53de-ac2c-2bf20f8c0e79
-- title:
--   Neighborhood: gen Atom succ subset
-- statement:
--   The Neighborhood construction uses the gen Atom succ subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L546-L549
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L546-L549

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.genAtom_succ_subset (k n : ℕ) :
    genAtom (idxSet (e P)) Set.univ (deltaOf k) (n + 1) ⊆
      genAtom (idxSet (e P)) Set.univ (deltaOf k) n := by sorry
