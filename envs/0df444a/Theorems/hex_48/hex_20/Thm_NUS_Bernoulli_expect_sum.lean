-- Prove2me | Theorems.hex_48.hex_20.Thm_NUS_Bernoulli_expect_sum
-- name    : NUS.Bernoulli.expect_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:20:06.69204+00:00
-- url     : https://prove2.me/theorems/48206cc1-4d71-461e-a5b4-d886a144d888
-- title:
--   Bernoulli: expect sum
-- statement:
--   The Bernoulli construction uses the expect sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L241-L247
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L241-L247

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_sum {κ : Type*} (θ : ℝ) (s : Finset κ) (F : κ → (ι → Bool) → ℝ) :
    expect θ (fun ω => ∑ k ∈ s, F k ω) = ∑ k ∈ s, expect θ (F k) := by sorry
