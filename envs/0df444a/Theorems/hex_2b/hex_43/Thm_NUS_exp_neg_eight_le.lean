-- Prove2me | Theorems.hex_2b.hex_43.Thm_NUS_exp_neg_eight_le
-- name    : NUS.exp_neg_eight_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:50:00.200101+00:00
-- url     : https://prove2.me/theorems/2b43417c-6790-4910-b8c2-fbfe13c48aa8
-- title:
--   NUS: exp neg eight le
-- statement:
--   The NUS construction uses the exp neg eight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L448-L458
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L448-L458

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u

theorem NUS.exp_neg_eight_le : Real.exp (-8) ≤ (1 / 256 : ℝ) := by sorry
