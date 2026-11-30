-- Prove2me | Theorems.hex_26.hex_64.Thm_Domain_Recursive_primrec_foldStepPacked
-- name    : Domain.Recursive.primrec_foldStepPacked
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:32:29.466572+00:00
-- url     : https://prove2.me/theorems/266452bf-3a2f-4a6f-9a97-b59158b92d0b
-- title:
--   Recursive: primrec fold Step Packed
-- statement:
--   `foldStep` (with the parameter packed into the state as `pair params state`) is primitive
--   recursive whenever the step `stp` is. This is the workhorse for `primrec_foldCode`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L782-L807
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L782-L807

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

theorem Domain.Recursive.primrec_foldStepPacked {stp : ℕ → ℕ} (hstp : Nat.Primrec stp) :
    Nat.Primrec (fun w => foldStep stp w.unpair.1 w.unpair.2) := by sorry
