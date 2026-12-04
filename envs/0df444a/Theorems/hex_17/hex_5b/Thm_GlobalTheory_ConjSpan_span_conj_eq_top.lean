-- Prove2me | Theorems.hex_17.hex_5b.Thm_GlobalTheory_ConjSpan_span_conj_eq_top
-- name    : GlobalTheory.ConjSpan.span_conj_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:59:41.22198+00:00
-- url     : https://prove2.me/theorems/175b2fc0-1c7a-509f-a36e-af9b627cb8f2
-- title:
--   Conj Span: span conj eq top
-- statement:
--   The Conj Span construction uses the span conj eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndepende.lean#L50-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndepende.lean#L50-L135

import Mathlib
import Definitions.hex_ed.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallRingEquivFixed
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndepende
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjSpan

theorem GlobalTheory.ConjSpan.span_conj_eq_top : ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (ι : Type) [Fintype ι]
    (e : ι → ℂ), (∀ c : ι → K, ∑ i, σ (c i) * e i = 0 → c = 0) →
    Submodule.span ℂ {v : ι → ℂ | ∃ φ : ℂ ≃+* ℂ, (∀ x, φ (σ x) = σ x) ∧ v = fun i => φ (e i)} = ⊤ := by sorry
