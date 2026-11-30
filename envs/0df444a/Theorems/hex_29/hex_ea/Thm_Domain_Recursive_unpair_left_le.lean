-- Prove2me | Theorems.hex_29.hex_ea.Thm_Domain_Recursive_unpair_left_le
-- name    : Domain.Recursive.unpair_left_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:59.884171+00:00
-- url     : https://prove2.me/theorems/29ea122d-a52d-5915-b69f-64a8d3423bd0
-- title:
--   Recursive: unpair left le
-- statement:
--   The Recursive construction uses the unpair left le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L716-L718
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L716-L718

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

theorem Domain.Recursive.unpair_left_le (n : ℕ) : n.unpair.1 ≤ n := by sorry
