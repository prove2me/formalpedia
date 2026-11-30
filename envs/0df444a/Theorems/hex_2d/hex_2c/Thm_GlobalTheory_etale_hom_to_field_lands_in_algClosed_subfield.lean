-- Prove2me | Theorems.hex_2d.hex_2c.Thm_GlobalTheory_etale_hom_to_field_lands_in_algClosed_subfield
-- name    : GlobalTheory.etale_hom_to_field_lands_in_algClosed_subfield
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:14.015074+00:00
-- url     : https://prove2.me/theorems/2d2ce317-c797-44ba-843a-bfab95a638ed
-- title:
--   Global Theory: etale hom to field lands in alg Closed subfield
-- statement:
--   The Global Theory construction uses the etale hom to field lands in alg Closed subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomToFieldFactorsAlgClosedSubfield.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomToFieldFactorsAlgClosedSubfield.lean#L8-L53

import Mathlib
import Definitions.hex_1a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomToFieldFactorsAlgClosedSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.etale_hom_to_field_lands_in_algClosed_subfield
    (A B K L : Type) [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] [Field K] [IsAlgClosed K] [Field L]
    (α : A →+* K) (ι : K →+* L) (β : B →+* L) :
    (∀ a ∈ maximalIdeal A, α a = 0) → β.comp (algebraMap A B) = ι.comp α →
      ∃ ψ : B →+* K, ψ.comp (algebraMap A B) = α ∧ ι.comp ψ = β := by sorry
