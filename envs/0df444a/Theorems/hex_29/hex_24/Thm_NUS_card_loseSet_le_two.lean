-- Prove2me | Theorems.hex_29.hex_24.Thm_NUS_card_loseSet_le_two
-- name    : NUS.card_loseSet_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:00:39.608037+00:00
-- url     : https://prove2.me/theorems/29246333-5173-4b9e-a5ca-6b507b50950c
-- title:
--   NUS: card lose Set le two
-- statement:
--   Switching off one coordinate uncovers at most two vertices.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L782-L807
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L782-L807

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.card_loseSet_le_two {R : Finset (Configuration V)}
    (hj : Set.InjOn Configuration.j (R : Set (Configuration V))) (σ ω : V → Bool) (u : V) :
    (loseSet R σ ω u).card ≤ 2 := by sorry
