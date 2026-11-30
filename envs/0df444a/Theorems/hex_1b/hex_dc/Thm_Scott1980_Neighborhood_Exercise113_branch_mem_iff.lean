-- Prove2me | Theorems.hex_1b.hex_dc.Thm_Scott1980_Neighborhood_Exercise113_branch_mem_iff
-- name    : Scott1980.Neighborhood.Exercise113.branch_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:01:15.133692+00:00
-- url     : https://prove2.me/theorems/1bdc1bf7-1901-590b-bd4a-a420deda677b
-- title:
--   Exercise113: branch mem iff
-- statement:
--   `cone σ ∈ branch p` iff `σ` is an initial segment of some `p ↾ n`, i.e. `σ` lies on the path.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L69-L77
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L69-L77

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise113.branch_mem_iff (p : ℕ → Bool) {σ : Str} :
    (branch p).mem (cone σ) ↔ ∃ n, σ <+: prefixSeq p n := by sorry
