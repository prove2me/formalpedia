-- Prove2me | solution 1 for GlobalTheory.Col.normOp_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:49.313715+00:00
-- url     : https://prove2.me/submissions/fdd72cf6-f78a-4618-b134-eed1c9e55516

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_98.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOneAddXPow
import Definitions.hex_ec.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpCongrOfBasis
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpCongr
import Theorems.hex_33.hex_63.Thm_GlobalTheory_Col_exists_basis_one_add_X_pow
import Theorems.hex_8b.hex_5f.Thm_GlobalTheory_Col_normOp_congr_of_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col
namespace GlobalTheory.Col
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ →
    ∀ (h₁ h₂ r : PowerSeries R) (k : ℕ), 1 ≤ k → IsUnit h₂ → h₁ = h₂ + (p : PowerSeries R) ^ k * r →
    ∃ r' : PowerSeries R, normOp p h₁ = normOp p h₂ + (p : PowerSeries R) ^ (k + 1) * r' := by
  intro R _ p hp σ hF h₁ h₂ r k hk hu he
  obtain ⟨b, hb⟩ := exists_basis_one_add_X_pow R p hF.complete
  exact normOp_congr_of_basis R p b hb h₁ h₂ r k hk hu he
end GlobalTheory.Col
