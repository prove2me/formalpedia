-- Prove2me | Theorems.hex_07.hex_7e.Thm_Domain_Recursive_RecDecidable_of_zero_one_char
-- name    : Domain.Recursive.RecDecidable.of_zero_one_char
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:59:54.360941+00:00
-- url     : https://prove2.me/theorems/077e85d8-72d7-5412-8e6a-c48db4dfaf7e
-- title:
--   Rec Decidable: of zero one char
-- statement:
--   **From a primitive-recursive `{0,1}` characteristic to `RecDecidable`.** This is the standard
--   bridge when an executable Bool decider has already been realized as a numeric `{0,1}` function; the
--   logical equivalence is supplied separately (do not reprove the mathematics).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L389-L391
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L389-L391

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

theorem Domain.Recursive.RecDecidable.of_zero_one_char {p : ℕ → Prop} {f : ℕ → ℕ} (hf : Nat.Primrec f)
    (_h01 : ∀ n, f n = 0 ∨ f n = 1) (hfe : ∀ n, p n ↔ f n = 1) : RecDecidable p := by sorry
