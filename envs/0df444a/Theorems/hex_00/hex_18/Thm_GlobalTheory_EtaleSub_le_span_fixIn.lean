-- Prove2me | Theorems.hex_00.hex_18.Thm_GlobalTheory_EtaleSub_le_span_fixIn
-- name    : GlobalTheory.EtaleSub.le_span_fixIn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:37.795348+00:00
-- url     : https://prove2.me/theorems/0018117f-7250-4cb7-9ed6-a3a76008117a
-- title:
--   Etale Sub: le span fix In
-- statement:
--   The Etale Sub construction uses the le span fix In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubOfMemSpan.lean#L54-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubOfMemSpan.lean#L54-L81

import Mathlib
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (φ : R →+* R) (Φ : M →+ M)

theorem GlobalTheory.EtaleSub.le_span_fixIn (hΦ : ∀ r x, Φ (r • x) = φ r • Φ x) (hs : ∀ y, ∃ b, φ b - b = y)
    (hI : ∀ I : Ideal R, (∀ x ∈ I, φ x ∈ I) → I ≤ Ideal.span {x | x ∈ I ∧ φ x = x})
    {ι : Type} [Finite ι] (f : ι → M →ₗ[R] R) (hf : ∀ i x, f i (Φ x) = φ (f i x))
    (hinj : ∀ x, (∀ i, f i x = 0) → x = 0)
    (U : Submodule R M) (hU : ∀ x ∈ U, Φ x ∈ U) : U ≤ Submodule.span R (fixIn Φ U) := by sorry
