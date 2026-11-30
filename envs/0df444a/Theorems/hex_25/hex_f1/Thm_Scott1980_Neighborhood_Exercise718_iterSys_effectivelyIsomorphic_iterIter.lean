-- Prove2me | Theorems.hex_25.hex_f1.Thm_Scott1980_Neighborhood_Exercise718_iterSys_effectivelyIsomorphic_iterIter
-- name    : Scott1980.Neighborhood.Exercise718.iterSys_effectivelyIsomorphic_iterIter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:49:52.424363+00:00
-- url     : https://prove2.me/theorems/25f15b28-3358-52b6-bbd4-f9662af6d4fd
-- title:
--   Exercise718: iter Sys effectively Isomorphic iter Iter
-- statement:
--   **Exercise 7.18 (Scott 1981, PRG-19).** If `D` is effectively given then `D^∞ ≅ (D^∞)^∞` is
--   effective.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise718.lean#L529-L531
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise718.lean#L529-L531

import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise718
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}
variable {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)
variable {P}

theorem Scott1980.Neighborhood.Exercise718.iterSys_effectivelyIsomorphic_iterIter (P : ComputablePresentation V) :
    EffectivelyIsomorphic (iterPresentation P) (iterPresentation (iterPresentation P)) := by sorry
