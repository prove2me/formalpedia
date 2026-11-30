-- Prove2me | Theorems.hex_03.hex_a1.Thm_Domain_Recursive_primrec_takeListTabFn
-- name    : Domain.Recursive.primrec_takeListTabFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:18.793136+00:00
-- url     : https://prove2.me/theorems/03a1723d-03f5-5154-ba73-bd7cc6734e2a
-- title:
--   Recursive: primrec take List Tab Fn
-- statement:
--   The Recursive construction uses the primrec take List Tab Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2887-L2891
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2887-L2891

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

theorem Domain.Recursive.primrec_takeListTabFn : Nat.Primrec takeListTabFn := by sorry
