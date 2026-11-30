-- Prove2me | Theorems.hex_17.hex_ce.Thm_GlobalTheory_TwistStab_stable_subgroup
-- name    : GlobalTheory.TwistStab.stable_subgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:24.903068+00:00
-- url     : https://prove2.me/theorems/17ceaee5-8565-42cd-91e5-ffed17b001bc
-- title:
--   Twist Stab: stable subgroup
-- statement:
--   The Twist Stab construction uses the stable subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormFixedDecomposition.lean#L46-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormFixedDecomposition.lean#L46-L160

import Mathlib
import Definitions.hex_13.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.TwistStab
variable {H : Type} [Group H]

theorem GlobalTheory.TwistStab.stable_subgroup : ∀ {H : Type} [Group H] (θ : H →* H) (K₀ : Subgroup H) (δ : H) (r : ℕ), 0 < r → (∀ h, (⇑θ)^[r] h = h) →
    (∀ k ∈ K₀, θ k ∈ K₀) → (∀ g : H, Subgroup.Commensurable (K₀.map (MulAut.conj g).toMonoidHom) K₀) →
    ∀ Z : Subgroup H, (∀ z ∈ Z, δ * θ z * δ⁻¹ ∈ Z) → (∀ z ∈ Z, (⇑((MulAut.conj δ).toMonoidHom.comp θ))^[r] z = z) →
    (∃ G : Finset H, (∀ g ∈ G, g ∈ Z) ∧ Z ≤ Subgroup.closure ((G : Set H) ∪ ((Z ⊓ K₀ : Subgroup H) : Set H))) →
    ∃ U : Subgroup H, U ≤ Z ∧ U ≤ K₀ ∧ (∀ u ∈ U, δ * θ u * δ⁻¹ ∈ U) ∧
      (∃ G : Finset H, (∀ g ∈ G, g ∈ Z) ∧ Z ≤ Subgroup.closure ((G : Set H) ∪ (U : Set H))) ∧
      (∀ h g : H, ∃ F : Finset H, ∀ z ∈ Z, ∀ k ∈ K₀, z = h * k * g → ∃ f ∈ F, ∃ u ∈ U, z = f * u) := by sorry
