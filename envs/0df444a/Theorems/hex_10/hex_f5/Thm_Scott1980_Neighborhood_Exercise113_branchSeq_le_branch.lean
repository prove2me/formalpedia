-- Prove2me | Theorems.hex_10.hex_f5.Thm_Scott1980_Neighborhood_Exercise113_branchSeq_le_branch
-- name    : Scott1980.Neighborhood.Exercise113.branchSeq_le_branch
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:56:30.874927+00:00
-- url     : https://prove2.me/theorems/10f53dac-1da4-5c57-9bc5-98a195a4f5b6
-- title:
--   Exercise113: branch Seq le branch
-- statement:
--   Every finite approximation `(p ↾ n)⊥` approximates the limit element `branch p`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L80-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L80-L81

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise113.branchSeq_le_branch (p : ℕ → Bool) (n : ℕ) : branchSeq p n ≤ branch p := by sorry
