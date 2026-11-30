-- Prove2me | Theorems.hex_1e.hex_48.Thm_Domain_Recursive_RecDecidable_em
-- name    : Domain.Recursive.RecDecidable.em
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:57.273595+00:00
-- url     : https://prove2.me/theorems/1e48d4c8-5670-5428-b299-cc5935457982
-- title:
--   Rec Decidable: em
-- statement:
--   Every recursively decidable predicate is **decidable** (the decider is `f n = 1`, decidable
--   equality on `ℕ`); useful for choice-free De Morgan.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L447-L451
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L447-L451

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

theorem Domain.Recursive.RecDecidable.em {p : ℕ → Prop} (hp : RecDecidable p) (n : ℕ) : p n ∨ ¬ p n := by sorry
