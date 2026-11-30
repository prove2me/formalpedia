-- Prove2me | Theorems.hex_21.hex_a0.Thm_Domain_Recursive_primrec_consStep2
-- name    : Domain.Recursive.primrec_consStep2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:57.742153+00:00
-- url     : https://prove2.me/theorems/21a067f1-af45-5632-9f0a-466b93d5ab91
-- title:
--   Recursive: primrec cons Step2
-- statement:
--   The Recursive construction uses the primrec cons Step2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L36-L40
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L36-L40

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_consStep2 : Nat.Primrec consStep2 := by sorry
