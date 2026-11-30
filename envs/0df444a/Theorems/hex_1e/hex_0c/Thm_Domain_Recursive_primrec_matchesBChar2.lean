-- Prove2me | Theorems.hex_1e.hex_0c.Thm_Domain_Recursive_primrec_matchesBChar2
-- name    : Domain.Recursive.primrec_matchesBChar2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:01.042212+00:00
-- url     : https://prove2.me/theorems/1e0ce126-8649-5627-aa4e-9620ca6fa6b0
-- title:
--   Recursive: primrec matches BChar2
-- statement:
--   **`matchesBChar` is jointly primitive recursive in `(fuel, sexprCode, wordCode)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3595-L3608
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3595-L3608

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
open Scott1980.Neighborhood Exercise722

theorem Domain.Recursive.primrec_matchesBChar2 :
    Nat.Primrec (fun s => matchesBChar s.unpair.1 s.unpair.2.unpair.1 s.unpair.2.unpair.2) := by sorry
