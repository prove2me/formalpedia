-- Prove2me | Theorems.hex_07.hex_f5.Thm_NUS_Bernoulli_expect_reindexOutcome
-- name    : NUS.Bernoulli.expect_reindexOutcome
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:34:53.238491+00:00
-- url     : https://prove2.me/theorems/07f5a395-1236-5e79-ade8-f2587bb630e6
-- title:
--   Bernoulli: expect reindex Outcome
-- statement:
--   The Bernoulli construction uses the expect reindex Outcome property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L96-L108
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L96-L108

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_reindexOutcome {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (θ : ℝ) (F : (a → Bool) → ℝ) :
    expect θ F = expect θ (fun w : b → Bool => F (reindexOutcome e w)) := by sorry
