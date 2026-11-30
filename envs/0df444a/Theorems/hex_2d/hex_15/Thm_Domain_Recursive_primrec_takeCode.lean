-- Prove2me | Theorems.hex_2d.hex_15.Thm_Domain_Recursive_primrec_takeCode
-- name    : Domain.Recursive.primrec_takeCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:21.848637+00:00
-- url     : https://prove2.me/theorems/2d155d0d-ce7b-5e00-a064-780d82ed1a16
-- title:
--   Recursive: primrec take Code
-- statement:
--   The Recursive construction uses the primrec take Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2904-L2912
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2904-L2912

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

theorem Domain.Recursive.primrec_takeCode : Nat.Primrec (fun t => takeCode t.unpair.1 t.unpair.2) := by sorry
