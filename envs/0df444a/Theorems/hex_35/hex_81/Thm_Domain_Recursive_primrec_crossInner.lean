-- Prove2me | Theorems.hex_35.hex_81.Thm_Domain_Recursive_primrec_crossInner
-- name    : Domain.Recursive.primrec_crossInner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:16.097564+00:00
-- url     : https://prove2.me/theorems/35813df6-b596-5852-8796-46a5145d6fe2
-- title:
--   Recursive: primrec cross Inner
-- statement:
--   The Recursive construction uses the primrec cross Inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L97-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L97-L100

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_crossInner {bop : ℕ → ℕ} (hbop : Nat.Primrec bop) :
    Nat.Primrec (fun t => crossInner bop t.unpair.1 t.unpair.2) := by sorry
