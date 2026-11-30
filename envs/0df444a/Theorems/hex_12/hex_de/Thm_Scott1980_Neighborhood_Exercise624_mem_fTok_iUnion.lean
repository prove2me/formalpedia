-- Prove2me | Theorems.hex_12.hex_de.Thm_Scott1980_Neighborhood_Exercise624_mem_fTok_iUnion
-- name    : Scott1980.Neighborhood.Exercise624.mem_fTok_iUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:39.464244+00:00
-- url     : https://prove2.me/theorems/12def60c-a8e3-541f-9ab5-418feb29b4ab
-- title:
--   Exercise624: mem f Tok i Union
-- statement:
--   **Additivity of `fTok`.** Every token of `fTok (⋃ₙ aₙ) (⋃ₙ bₙ)` already lies in some
--   `fTok aₙ bₙ`. The nested `true`-branch (the product copy `0p` inside `1(gTok p q)`) still references
--   at most one coordinate, so a single finite stage suffices.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L111-L122
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L111-L122

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.mem_fTok_iUnion {a b : ℕ → Set Str} {w : Str}
    (hw : w ∈ fTok (⋃ n, a n) (⋃ n, b n)) : ∃ n, w ∈ fTok (a n) (b n) := by sorry
