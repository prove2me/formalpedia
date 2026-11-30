-- Prove2me | Theorems.hex_1a.hex_bd.Thm_Domain_Recursive_primrec_dropListTabFn
-- name    : Domain.Recursive.primrec_dropListTabFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:20.170337+00:00
-- url     : https://prove2.me/theorems/1abdb4b4-cd7f-503b-99e2-bd5232306375
-- title:
--   Recursive: primrec drop List Tab Fn
-- statement:
--   The Recursive construction uses the primrec drop List Tab Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2914-L2919
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2914-L2919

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

theorem Domain.Recursive.primrec_dropListTabFn : Nat.Primrec dropListTabFn := by sorry
