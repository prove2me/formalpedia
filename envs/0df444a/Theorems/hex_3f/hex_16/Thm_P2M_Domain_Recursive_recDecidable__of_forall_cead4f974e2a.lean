-- Prove2me | Theorems.hex_3f.hex_16.Thm_P2M_Domain_Recursive_recDecidable__of_forall_cead4f974e2a
-- name    : P2M_Domain_Recursive_recDecidable__of_forall_cead4f974e2a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:08.818308+00:00
-- url     : https://prove2.me/theorems/3f162080-d950-57b0-a009-887c1fda14f6
-- title:
--   P2 M Domain Recursive rec Decidable  of forall cead4f974e2a: P2 M Domain Recursive rec Decidable  of forall cead4f974e2a
-- statement:
--   An always-true binary relation is recursively decidable (constant decider `1`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L413-L414
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L413-L414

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

theorem P2M_Domain_Recursive_recDecidable__of_forall_cead4f974e2a {r : ℕ → ℕ → Prop} (h : ∀ n m, r n m) : RecDecidable₂ r := by sorry

alias «Domain».«Recursive».«recDecidable₂_of_forall» := P2M_Domain_Recursive_recDecidable__of_forall_cead4f974e2a
