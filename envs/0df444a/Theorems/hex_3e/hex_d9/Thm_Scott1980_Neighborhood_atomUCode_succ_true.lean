-- Prove2me | Theorems.hex_3e.hex_d9.Thm_Scott1980_Neighborhood_atomUCode_succ_true
-- name    : Scott1980.Neighborhood.atomUCode_succ_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:57.013487+00:00
-- url     : https://prove2.me/theorems/3ed99783-01e4-5bf1-8c58-efbdad5e3a51
-- title:
--   Neighborhood: atom UCode succ true
-- statement:
--   The Neighborhood construction uses the atom UCode succ true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L994-L1035
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L994-L1035

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_succ_true {k n : ℕ} (hne : atomUEmpty P (n + 1) k = 0)
    (hδ : deltaOf k n = true) :
    UX (atomUCode P (n + 1) k) = UX (atomUCode P n k) ∩ UX (YseqCode P n) := by sorry
