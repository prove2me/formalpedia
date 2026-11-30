-- Prove2me | Theorems.hex_36.hex_c3.Thm_NUS_multiset_pair_eq_pair
-- name    : NUS.multiset_pair_eq_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:31:14.196487+00:00
-- url     : https://prove2.me/theorems/36c303cb-112b-4e41-bc4b-53fdb0c6bfc7
-- title:
--   NUS: multiset pair eq pair
-- statement:
--   Equality of two-element multisets, spelled out.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L22-L33
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L22-L33

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
set_option autoImplicit false
open NUS
open Finset

theorem NUS.multiset_pair_eq_pair {α : Type*} {a b c d : α} :
    ({a, b} : Multiset α) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by sorry
