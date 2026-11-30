-- Prove2me | Theorems.hex_47.hex_11.Thm_Domain_Recursive_decodeFuelOkChar_fuelTable_eq
-- name    : Domain.Recursive.decodeFuelOkChar_fuelTable_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:02:41.599172+00:00
-- url     : https://prove2.me/theorems/47114dd5-3852-5eae-9f5b-babff670f84a
-- title:
--   Recursive: decode Fuel Ok Char fuel Table eq
-- statement:
--   The Recursive construction uses the decode Fuel Ok Char fuel Table eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2387-L2393
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2387-L2393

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

theorem Domain.Recursive.decodeFuelOkChar_fuelTable_eq :
    ∀ fuel bound c, c ≤ bound →
      nthCode (fuelTable decodeFuelOkCharLookup bound fuel) c 0 = decodeFuelOkChar fuel c := by sorry
