-- Prove2me | Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
-- name    : Domain.Recursive.RecDecidable.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:47:23.474941+00:00
-- url     : https://prove2.me/theorems/3259d38f-623f-5e6b-9044-e76e1cfaa2df
-- title:
--   Rec Decidable: comp
-- statement:
--   **Reindexing.** If `p` is recursively decidable and `g` is primitive recursive, then
--   `fun n => p (g n)` is recursively decidable.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L367-L370
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L367-L370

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

theorem Domain.Recursive.RecDecidable.comp {p : ℕ → Prop} (hp : RecDecidable p) {g : ℕ → ℕ}
    (hg : Nat.Primrec g) : RecDecidable (fun n => p (g n)) := by sorry
