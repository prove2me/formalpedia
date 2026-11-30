-- Prove2me | Theorems.hex_08.hex_1e.Thm_Domain_Recursive_primrec_lorStep
-- name    : Domain.Recursive.primrec_lorStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:48:33.619996+00:00
-- url     : https://prove2.me/theorems/081e2fee-cad3-5edb-bde5-708db1d8cd86
-- title:
--   Recursive: primrec lor Step
-- statement:
--   The Recursive construction uses the primrec lor Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1487-L1497
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1487-L1497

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

theorem Domain.Recursive.primrec_lorStep : Nat.Primrec lorStep := by sorry
