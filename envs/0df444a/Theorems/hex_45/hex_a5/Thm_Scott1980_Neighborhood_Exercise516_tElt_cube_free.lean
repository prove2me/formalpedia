-- Prove2me | Theorems.hex_45.hex_a5.Thm_Scott1980_Neighborhood_Exercise516_tElt_cube_free
-- name    : Scott1980.Neighborhood.Exercise516.tElt_cube_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:28.229133+00:00
-- url     : https://prove2.me/theorems/45a5fde9-4d27-5a9f-b39f-9c6e57d26cd6
-- title:
--   Exercise516: t Elt cube free
-- statement:
--   **Exercise 5.16 (Scott 1981, PRG-19) — `t` is cube-free.** Scott's literal statement: `t` is not
--   of the form `u·a·a·a·v` for any finite prefix `u` and nonempty finite block `a`. (`v` is whatever
--   follows; we phrase "`u·a·a·a` is a prefix of `t`" as `(u·a·a·a)⊥ ⊑ t`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L204-L238
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L204-L238

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
open Example44 ExampleB NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise516.tElt_cube_free (u a : Str) (ha : a ≠ []) :
    ¬ strBot (u ++ a ++ a ++ a) ≤ tElt := by sorry
