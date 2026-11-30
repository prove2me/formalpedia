-- Prove2me | Theorems.hex_47.hex_83.Thm_GlobalTheory_localization_pullback_square_of_lift
-- name    : GlobalTheory.localization_pullback_square_of_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:48:44.163577+00:00
-- url     : https://prove2.me/theorems/4783114d-7299-5398-b034-6093cf2307d2
-- title:
--   Global Theory: localization pullback square of lift
-- statement:
--   The Global Theory construction uses the localization pullback square of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationPreservesRingPullbackSquare.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationPreservesRingPullbackSquare.lean#L24-L45

import Mathlib
import Definitions.hex_53.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMkOfComp
import Definitions.hex_9d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationPreservesRingPullbackSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.localization_pullback_square_of_lift {A R₀ A' B₀ : Type} [CommRing A] [CommRing R₀] [CommRing A'] [CommRing B₀]
    (φ : A →+* R₀) (ψ : A →+* A') (α : R₀ →+* B₀) (κ : A' →+* B₀) (hsq : α.comp φ = κ.comp ψ)
    (hinj : ∀ a, φ a = 0 → ψ a = 0 → a = 0) (hlift : ∀ r c, α r = κ c → ∃ a, φ a = r ∧ ψ a = c)
    (s : A) (LA LR LA' LB : Type) [CommRing LA] [CommRing LR] [CommRing LA'] [CommRing LB]
    [Algebra A LA] [Algebra R₀ LR] [Algebra A' LA'] [Algebra B₀ LB]
    [IsLocalization.Away s LA] [IsLocalization.Away (φ s) LR] [IsLocalization.Away (ψ s) LA']
    [IsLocalization.Away (α (φ s)) LB]
    (Φ : LA →+* LR) (Ψ : LA →+* LA') (Aα : LR →+* LB) (Kκ : LA' →+* LB)
    (hΦ : Φ.comp (algebraMap A LA) = (algebraMap R₀ LR).comp φ)
    (hΨ : Ψ.comp (algebraMap A LA) = (algebraMap A' LA').comp ψ)
    (hA : Aα.comp (algebraMap R₀ LR) = (algebraMap B₀ LB).comp α)
    (hK : Kκ.comp (algebraMap A' LA') = (algebraMap B₀ LB).comp κ) :
    (∀ t, Φ t = 0 → Ψ t = 0 → t = 0) ∧ ∀ a b, Aα a = Kκ b → ∃ t, Φ t = a ∧ Ψ t = b := by sorry
