-- Prove2me | Theorems.hex_39.hex_25.Thm_Domain_Recursive_primrec_allBinDigitsChar
-- name    : Domain.Recursive.primrec_allBinDigitsChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:22.572062+00:00
-- url     : https://prove2.me/theorems/392501bb-d55b-428a-b661-5899c19dca5d
-- title:
--   Recursive: primrec all Bin Digits Char
-- statement:
--   The Recursive construction uses the primrec all Bin Digits Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1797-L1800
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1797-L1800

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
set_option maxHeartbeats 800000

theorem Domain.Recursive.primrec_allBinDigitsChar : Nat.Primrec allBinDigitsChar := by sorry
