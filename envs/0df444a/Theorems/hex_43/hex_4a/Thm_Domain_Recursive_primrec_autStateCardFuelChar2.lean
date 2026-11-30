-- Prove2me | Theorems.hex_43.hex_4a.Thm_Domain_Recursive_primrec_autStateCardFuelChar2
-- name    : Domain.Recursive.primrec_autStateCardFuelChar2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:13.903991+00:00
-- url     : https://prove2.me/theorems/434a247b-e7cf-53d6-a43f-dd07c5a3c6ef
-- title:
--   Recursive: primrec aut State Card Fuel Char2
-- statement:
--   **`autStateCardFuelChar` is jointly primitive recursive in `(fuel, code)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3205-L3218
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3205-L3218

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

theorem Domain.Recursive.primrec_autStateCardFuelChar2 :
    Nat.Primrec (fun s => autStateCardFuelChar s.unpair.1 s.unpair.2) := by sorry
