-- Prove2me | Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
-- name    : Domain.Recursive.isOne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:47:07.525533+00:00
-- url     : https://prove2.me/theorems/17852759-3c19-5b45-a7f9-f3a3188e0727
-- title:
--   Recursive: is One one
-- statement:
--   The Recursive construction uses the is One one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L913-L913
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L913-L913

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

theorem Domain.Recursive.isOne_one : isOne 1 = 1 := by sorry
