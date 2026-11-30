-- Prove2me | Theorems.hex_0b.hex_3d.Thm_Scott1980_Neighborhood_Exercise824_isFinitaryProjection_chain
-- name    : Scott1980.Neighborhood.Exercise824.isFinitaryProjection_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:18.551967+00:00
-- url     : https://prove2.me/theorems/0b3d4569-9380-581c-b10b-e0abdda057b7
-- title:
--   Exercise824: is Finitary Projection chain
-- statement:
--   Every approximant pair `(aOp s t n, bOp s t n)` consists of finitary projections, provided
--   `s`/`t` send pairs of finitary projections to finitary projections.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L228-L240
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L228-L240

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.isFinitaryProjection_chain (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b)) :
    ∀ n, IsFinitaryProjection (aOp s t n) ∧ IsFinitaryProjection (bOp s t n) := by sorry
