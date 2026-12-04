-- Prove2me | Theorems.hex_0b.hex_c1.Thm_GlobalTheory_ConjSpan_exists_eq_of_forall_fixed
-- name    : GlobalTheory.ConjSpan.exists_eq_of_forall_fixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:59:37.518262+00:00
-- url     : https://prove2.me/theorems/0bc12ea8-fe5a-5333-ab7d-989468cb3526
-- title:
--   Conj Span: exists eq of forall fixed
-- statement:
--   The Conj Span construction uses the exists eq of forall fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndepende.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndepende.lean#L41-L48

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

theorem GlobalTheory.ConjSpan.exists_eq_of_forall_fixed (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (z : ℂ)
    (hz : ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → τ z = z) : ∃ c : K, σ c = z := by sorry
