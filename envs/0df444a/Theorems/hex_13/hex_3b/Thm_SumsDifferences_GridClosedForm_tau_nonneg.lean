-- Prove2me | Theorems.hex_13.hex_3b.Thm_SumsDifferences_GridClosedForm_tau_nonneg
-- name    : SumsDifferences.GridClosedForm.tau_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:57:05.125965+00:00
-- url     : https://prove2.me/theorems/133bc085-7bdd-5504-8319-d0ccd7da919c
-- title:
--   Grid Closed Form: tau nonneg
-- statement:
--   The Grid Closed Form construction uses the tau nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L164-L171
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L164-L171

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf

theorem SumsDifferences.GridClosedForm.tau_nonneg (m : ℕ) : 0 ≤ tau f m := by sorry
