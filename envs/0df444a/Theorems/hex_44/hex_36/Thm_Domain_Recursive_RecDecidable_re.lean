-- Prove2me | Theorems.hex_44.hex_36.Thm_Domain_Recursive_RecDecidable_re
-- name    : Domain.Recursive.RecDecidable.re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:47:54.41772+00:00
-- url     : https://prove2.me/theorems/44367ed7-b423-5fc6-812d-d12355875442
-- title:
--   Rec Decidable: re
-- statement:
--   **Every recursively decidable predicate is recursively enumerable.** Use the decider as the
--   relation `q ⟨i, n⟩ := p n` (a reindex of `p` along `unpair.2`, dropping the search variable `i`); the
--   witness `i = 0` makes the projection trivial.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L493-L496
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L493-L496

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

theorem Domain.Recursive.RecDecidable.re {p : ℕ → Prop} (hp : RecDecidable p) : REPred p := by sorry
