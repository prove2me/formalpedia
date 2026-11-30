-- Prove2me | Theorems.hex_39.hex_bd.Thm_Scott1980_Neighborhood_Exercise824_isFinitaryProjection_aStar_bStar
-- name    : Scott1980.Neighborhood.Exercise824.isFinitaryProjection_aStar_bStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:02:58.730853+00:00
-- url     : https://prove2.me/theorems/39bdaeea-d5e8-51d0-8fb3-161012d34a05
-- title:
--   Exercise824: is Finitary Projection a Star b Star
-- statement:
--   **Exercise 8.24, Claim 1.** Provided `s`/`t` map pairs of finitary projections to finitary
--   projections, the simultaneous fixed point `(aStar s t, bStar s t)` really consists of finitary
--   projections.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L245-L322
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L245-L322

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.isFinitaryProjection_aStar_bStar (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b)) :
    IsFinitaryProjection (aStar s t) ∧ IsFinitaryProjection (bStar s t) := by sorry
