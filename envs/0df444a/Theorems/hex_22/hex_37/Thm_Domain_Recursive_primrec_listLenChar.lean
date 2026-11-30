-- Prove2me | Theorems.hex_22.hex_37.Thm_Domain_Recursive_primrec_listLenChar
-- name    : Domain.Recursive.primrec_listLenChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:36.08316+00:00
-- url     : https://prove2.me/theorems/22370039-964b-565a-96be-e3324f1b90a3
-- title:
--   Recursive: primrec list Len Char
-- statement:
--   The Recursive construction uses the primrec list Len Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2439-L2442
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2439-L2442

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_listLenChar : Nat.Primrec listLenChar := by sorry
