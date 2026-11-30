-- Prove2me | Theorems.hex_46.hex_d5.Thm_GlobalTheory_CMNorm_span_ind
-- name    : GlobalTheory.CMNorm.span_ind
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:47:23.204982+00:00
-- url     : https://prove2.me/theorems/46d5a08c-8e7f-4205-8846-7a6496b1f405
-- title:
--   CMNorm: span ind
-- statement:
--   The CMNorm construction uses the span ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L9-L19

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]

theorem GlobalTheory.CMNorm.span_ind (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤) {p : R → Prop}
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (a : A) x, p x → p (a • x))
    (hι : ∀ a, p (ι a)) (r : R) : p r := by sorry
