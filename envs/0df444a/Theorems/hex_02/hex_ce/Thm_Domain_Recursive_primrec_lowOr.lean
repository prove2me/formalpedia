-- Prove2me | Theorems.hex_02.hex_ce.Thm_Domain_Recursive_primrec_lowOr
-- name    : Domain.Recursive.primrec_lowOr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:43:11.581361+00:00
-- url     : https://prove2.me/theorems/02ce669b-781a-5df0-99db-4685586a205a
-- title:
--   Recursive: primrec low Or
-- statement:
--   The Recursive construction uses the primrec low Or property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1454-L1458
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1454-L1458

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

theorem Domain.Recursive.primrec_lowOr : Nat.Primrec (fun t => lowOr t.unpair.1 t.unpair.2) := by sorry
