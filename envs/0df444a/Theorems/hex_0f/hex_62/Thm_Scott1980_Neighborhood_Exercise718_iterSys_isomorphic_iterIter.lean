-- Prove2me | Theorems.hex_0f.hex_62.Thm_Scott1980_Neighborhood_Exercise718_iterSys_isomorphic_iterIter
-- name    : Scott1980.Neighborhood.Exercise718.iterSys_isomorphic_iterIter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:25:07.248753+00:00
-- url     : https://prove2.me/theorems/0f62173d-bb1b-5223-aff1-0f91a0edeb63
-- title:
--   Exercise718: iter Sys isomorphic iter Iter
-- statement:
--   As a corollary, `D^∞ ≅ (D^∞)^∞` as domains (Scott's underlying isomorphism).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise718.lean#L534-L536
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise718.lean#L534-L536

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

theorem Scott1980.Neighborhood.Exercise718.iterSys_isomorphic_iterIter (P : ComputablePresentation V) :
    iterSys V ≅ᴰ iterSys (iterSys V) := by sorry
