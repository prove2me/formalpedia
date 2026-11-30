-- Prove2me | Theorems.hex_2c.hex_91.Thm_Scott1980_Neighborhood_DAtom_cons_pos
-- name    : Scott1980.Neighborhood.DAtom_cons_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:56:31.770795+00:00
-- url     : https://prove2.me/theorems/2c9155cf-8785-551e-be99-cfe0892be99a
-- title:
--   Neighborhood: DAtom cons pos
-- statement:
--   `DAtom` gains a positive constraint by intersecting with `idxSet`, prepended.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L330-L332
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L330-L332

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DAtom_cons_pos (Q : ComputablePresentation D) (i : ℕ) (pos neg : List ℕ) :
    DAtom Q (i :: pos) neg = idxSet Q.X i ∩ DAtom Q pos neg := by sorry
