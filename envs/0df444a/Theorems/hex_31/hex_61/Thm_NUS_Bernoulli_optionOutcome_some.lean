-- Prove2me | Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
-- name    : NUS.Bernoulli.optionOutcome_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:03.064024+00:00
-- url     : https://prove2.me/theorems/31617725-4545-4d0e-a305-6996c37021cd
-- title:
--   Bernoulli: option Outcome some
-- statement:
--   The Bernoulli construction uses the option Outcome some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L52-L53
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L52-L53

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.optionOutcome_some {i : Type*} (b : Bool) (a : i → Bool) (t : i) :
    optionOutcome b a (some t) = a t := by sorry

attribute [defeq] NUS.Bernoulli.optionOutcome_some
