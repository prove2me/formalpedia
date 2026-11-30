-- Prove2me | Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
-- name    : Domain.Recursive.REPred.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:47:25.331644+00:00
-- url     : https://prove2.me/theorems/18f1a3ba-7429-5e9f-9131-4fa34d2ffa1d
-- title:
--   REPred: comp
-- statement:
--   **Reindexing.** If `p` is r.e. and `g` is primitive recursive, then `fun n => p (g n)` is r.e.
--   (absorb `g` into the decidable relation along `unpair.2`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L520-L526
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L520-L526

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

theorem Domain.Recursive.REPred.comp {p : ℕ → Prop} (hp : REPred p) {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    REPred (fun n => p (g n)) := by sorry
