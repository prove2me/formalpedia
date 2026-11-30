-- Prove2me | Theorems.hex_24.hex_90.Thm_Domain_Recursive_primrec_decodeFuelOkCharLookup
-- name    : Domain.Recursive.primrec_decodeFuelOkCharLookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:02:43.563133+00:00
-- url     : https://prove2.me/theorems/24900793-4545-5212-9cc7-210a9ec0439a
-- title:
--   Recursive: primrec decode Fuel Ok Char Lookup
-- statement:
--   The Recursive construction uses the primrec decode Fuel Ok Char Lookup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2327-L2385
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2327-L2385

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

theorem Domain.Recursive.primrec_decodeFuelOkCharLookup : Nat.Primrec decodeFuelOkCharLookup := by sorry
