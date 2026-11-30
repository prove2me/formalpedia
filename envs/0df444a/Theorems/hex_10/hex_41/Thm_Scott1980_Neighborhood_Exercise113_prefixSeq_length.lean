-- Prove2me | Theorems.hex_10.hex_41.Thm_Scott1980_Neighborhood_Exercise113_prefixSeq_length
-- name    : Scott1980.Neighborhood.Exercise113.prefixSeq_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:33:52.492124+00:00
-- url     : https://prove2.me/theorems/104104ef-66b0-50de-87b5-018c803784da
-- title:
--   Exercise113: prefix Seq length
-- statement:
--   The Exercise113 construction uses the prefix Seq length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L43-L46
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise113.lean#L43-L46

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise113.prefixSeq_length (p : ℕ → Bool) (n : ℕ) : (prefixSeq p n).length = n := by sorry
