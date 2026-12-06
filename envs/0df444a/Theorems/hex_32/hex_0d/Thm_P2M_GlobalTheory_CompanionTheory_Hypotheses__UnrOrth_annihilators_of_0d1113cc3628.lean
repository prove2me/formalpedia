-- Prove2me | Theorems.hex_32.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_annihilators_of_0d1113cc3628
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_annihilators_of_0d1113cc3628
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:29.279103+00:00
-- url     : https://prove2.me/theorems/320d9bdf-aab0-5fff-9df6-d32e2f7ed376
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth annihilators of 0d1113cc3628: P2 M Global Theory Companion Theory Hypotheses  Unr Orth annihilators of 0d1113cc3628
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth annihilators of 0d1113cc3628 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth annihilators of 0d1113cc3628 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L493-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L493-L543

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {n : ℕ} [NeZero n] {D M : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [AddCommGroup M] [Module (ZMod n) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_annihilators_of_0d1113cc3628 (χ : D →* (ZMod n)ˣ) (hχ : ContAction (charRep χ))
    (rho : Representation (ZMod n) D M) (hrho : ContAction rho) (I : Subgroup D) (φ : D)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hdeg : ∀ N : ℕ, 0 < N → ∃ d : D →* Multiplicative (ZMod N), IsOpen (d.ker : Set D) ∧
      (∀ σ ∈ I, d σ = 1) ∧ d φ = Multiplicative.ofAdd 1)
    (hχI : ∀ σ ∈ I, χ σ = 1) (hI : ∀ σ ∈ I, rho σ = 1)
    (f1 : Finite (H1 rho)) (f1' : Finite (H1 (twDual χ rho)))
    (inv : H2 (charRep χ) ≃ₗ[ZMod n] ZMod n)
    (hb : Function.Bijective (cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id)))
    (hb' : Function.Bijective (cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id)).flip)
    (h20 : Function.Bijective (cup20 χ rho (MonoidHom.id _)))
    (hE : Nat.card (H1 rho) = Nat.card (H0 rho) * Nat.card (H2 rho)) :
    (∀ x : H1 rho, x ∈ H1ur rho I ↔ ∀ y ∈ H1ur (twDual χ rho) I,
      cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id) y x = 0) ∧
    (∀ y : H1 (twDual χ rho), y ∈ H1ur (twDual χ rho) I ↔ ∀ x ∈ H1ur rho I,
      cupH1H1TwistedDual χ rho (MonoidHom.id _) (hrho.comp' continuous_id) y x = 0) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«annihilators_of» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_annihilators_of_0d1113cc3628
