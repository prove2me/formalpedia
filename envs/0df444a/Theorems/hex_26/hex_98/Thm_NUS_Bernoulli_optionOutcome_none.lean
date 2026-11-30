-- Prove2me | Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
-- name    : NUS.Bernoulli.optionOutcome_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:35:50.209828+00:00
-- url     : https://prove2.me/theorems/2698b809-ce4c-44fe-aaf2-70605d69337c
-- title:
--   Bernoulli: option Outcome none
-- statement:
--   The Bernoulli construction uses the option Outcome none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L49-L50
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L49-L50

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.optionOutcome_none {i : Type*} (b : Bool) (a : i → Bool) :
    optionOutcome b a none = b := by sorry

attribute [defeq] NUS.Bernoulli.optionOutcome_none
