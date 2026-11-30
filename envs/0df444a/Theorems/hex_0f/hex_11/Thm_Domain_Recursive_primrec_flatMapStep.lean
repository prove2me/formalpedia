-- Prove2me | Theorems.hex_0f.hex_11.Thm_Domain_Recursive_primrec_flatMapStep
-- name    : Domain.Recursive.primrec_flatMapStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:33.057605+00:00
-- url     : https://prove2.me/theorems/0f111922-0392-40dc-ac9c-8089e4e885d0
-- title:
--   Recursive: primrec flat Map Step
-- statement:
--   The Recursive construction uses the primrec flat Map Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L210-L217
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L210-L217

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_flatMapStep {f : ℕ → ℕ} (hf : Nat.Primrec f) : Nat.Primrec (flatMapStep f) := by sorry
