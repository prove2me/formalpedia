-- Prove2me | solution 1 for GlobalTheory.T.twisted_fixed_coset_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:05.068089+00:00
-- url     : https://prove2.me/submissions/b1870a34-1d62-41b1-9615-00fa03de0cef

import Mathlib
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition
import Mathlib
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecompositionStatement
import Theorems.hex_b7.hex_1e.Thm_GlobalTheory_TwLangAb_exists_finite_reps_of_twisted_lang


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {H : Type} [Group H] (Z U : Subgroup H) (τ : H →* H) (r : ℕ), 0 < r → (∀ z ∈ Z, τ z ∈ Z) →
    (∀ z ∈ Z, (⇑τ)^[r] z = z) → (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) → U ≤ Z → (∀ u ∈ U, τ u ∈ U) →
    (∃ G : Finset H, (∀ g ∈ G, g ∈ Z) ∧ Z ≤ Subgroup.closure ((G : Set H) ∪ (U : Set H))) →
    ∀ F : Finset H, ∃ S : Finset H, ∀ t ∈ Z, (∃ f ∈ F, ∃ u ∈ U, t⁻¹ * τ t = f * u) →
      ∃ b ∈ Z, τ b = b ∧ ∃ s ∈ S, ∃ u ∈ U, t = b * s * u := by
  first | (exact @GlobalTheory.TwLangAb.exists_finite_reps_of_twisted_lang) | (exact GlobalTheory.TwLangAb.exists_finite_reps_of_twisted_lang) | (intros; apply GlobalTheory.TwLangAb.exists_finite_reps_of_twisted_lang <;> assumption)
end _root_.GlobalTheory.T
