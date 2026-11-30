-- Prove2me | Theorems.hex_26.hex_50.Thm_Domain_Recursive_autStateCardFuelChar_fuelTable_eq
-- name    : Domain.Recursive.autStateCardFuelChar_fuelTable_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:09.367799+00:00
-- url     : https://prove2.me/theorems/2650a2d4-e88f-4e48-ae32-dd100ede41f4
-- title:
--   Recursive: aut State Card Fuel Char fuel Table eq
-- statement:
--   The Recursive construction uses the aut State Card Fuel Char fuel Table eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3196-L3202
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3196-L3202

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
open Scott1980.Neighborhood Exercise722

theorem Domain.Recursive.autStateCardFuelChar_fuelTable_eq :
    ∀ fuel bound c, c ≤ bound →
      nthCode (fuelTable autStateCardFuelCharLookup bound fuel) c 0 = autStateCardFuelChar fuel c := by sorry
