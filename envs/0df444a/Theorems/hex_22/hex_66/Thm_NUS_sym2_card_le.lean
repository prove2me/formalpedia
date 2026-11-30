-- Prove2me | Theorems.hex_22.hex_66.Thm_NUS_sym2_card_le
-- name    : NUS.sym2_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:53:10.19752+00:00
-- url     : https://prove2.me/theorems/2266b324-e581-4ce3-ab98-c967b055089f
-- title:
--   NUS: sym2 card le
-- statement:
--   A `Finset V` of cardinality `≤ 2` containing the support of a `Sym2 V`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L644-L651
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L644-L651

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]

theorem NUS.sym2_card_le (z : Sym2 V) (s : Finset V) (h : ∀ v ∈ s, v ∈ z) : s.card ≤ 2 := by sorry
