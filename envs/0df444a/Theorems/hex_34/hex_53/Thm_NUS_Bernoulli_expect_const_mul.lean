-- Prove2me | Theorems.hex_34.hex_53.Thm_NUS_Bernoulli_expect_const_mul
-- name    : NUS.Bernoulli.expect_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:05:43.750234+00:00
-- url     : https://prove2.me/theorems/34531ebf-669e-4e67-acad-5cd1a25a8feb
-- title:
--   Bernoulli: expect const mul
-- statement:
--   The Bernoulli construction uses the expect const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L235-L239
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L235-L239

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.expect_const_mul (θ c : ℝ) (F : (ι → Bool) → ℝ) :
    expect θ (fun ω => c * F ω) = c * expect θ F := by sorry
