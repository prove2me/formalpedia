-- Prove2me | Theorems.hex_3f.hex_58.Thm_N4Code_bitXor_self
-- name    : N4Code.bitXor_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T09:56:25.098014+00:00
-- url     : https://prove2.me/theorems/3f589711-b461-5b6f-8dc8-27e6b8fef425
-- title:
--   N4 Code: bit Xor self
-- statement:
--   XOR with itself is the zero word.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Basic.lean#L41-L43
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Basic.lean#L41-L43

import Definitions.hex_a8.hex_a3.Def_N4Code_Definitions
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Definitions.hex_4e.hex_41.Def_N4Code_Basic
set_option autoImplicit true
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
open N4Code

theorem N4Code.bitXor_self {n : ℕ} (x : Word n) : bitXor x x = fun _ => false := by sorry
