-- Prove2me | Theorems.hex_3d.hex_7a.Thm_P2M_Domain_Recursive_pair_le_pair_right__c41ea51a4250
-- name    : P2M_Domain_Recursive_pair_le_pair_right__c41ea51a4250
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:31.285607+00:00
-- url     : https://prove2.me/theorems/3d7a1a55-e5a0-5b10-8391-dd57bc9d927d
-- title:
--   P2 M Domain Recursive pair le pair right  c41ea51a4250: P2 M Domain Recursive pair le pair right  c41ea51a4250
-- statement:
--   Weak version of mathlib's `Nat.pair_lt_pair_right`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L727-L730
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L727-L730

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

theorem P2M_Domain_Recursive_pair_le_pair_right__c41ea51a4250 (a : ℕ) {b b' : ℕ} (h : b ≤ b') : Nat.pair a b ≤ Nat.pair a b' := by sorry

alias «Domain».«Recursive».«pair_le_pair_right'» := P2M_Domain_Recursive_pair_le_pair_right__c41ea51a4250
