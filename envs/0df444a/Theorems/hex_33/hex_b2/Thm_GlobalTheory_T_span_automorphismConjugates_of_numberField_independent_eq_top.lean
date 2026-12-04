-- Prove2me | Theorems.hex_33.hex_b2.Thm_GlobalTheory_T_span_automorphismConjugates_of_numberField_independent_eq_top
-- name    : GlobalTheory.T.span_automorphismConjugates_of_numberField_independent_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:20:39.580897+00:00
-- url     : https://prove2.me/theorems/33b2b919-2057-5567-b532-3769d27d5c6f
-- title:
--   T: span automorphism Conjugates of number Field independent eq top
-- statement:
--   The T construction uses the span automorphism Conjugates of number Field independent eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndependeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndependeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndepende
import Definitions.hex_91.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndependeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.span_automorphismConjugates_of_numberField_independent_eq_top : ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (ι : Type) [Fintype ι] (e : ι → ℂ), (∀ c : ι → K, ∑ i, σ (c i) * e i = 0 → c = 0) → Submodule.span ℂ {v : ι → ℂ | ∃ φ : ℂ ≃+* ℂ, (∀ x, φ (σ x) = σ x) ∧ v = fun i => φ (e i)} = ⊤ := by sorry
