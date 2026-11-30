-- Prove2me | solution 1 for GlobalTheory.SplitDP.exists_dp_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:16:31.168594+00:00
-- url     : https://prove2.me/submissions/348d42ce-b8a5-44fe-8cc0-675b2f75badd

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_f2.hex_c1.Thm_GlobalTheory_SplitDP_th_of_mem
import Theorems.hex_3f.hex_1b.Thm_GlobalTheory_SplitDP_th_algebraMap
import Theorems.hex_2a.hex_7d.Thm_GlobalTheory_SplitDP_isPreDividedPowers_th
import Theorems.hex_32.hex_42.Thm_GlobalTheory_SplitDP_ext_eq_span
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_SplitDP_th_comp
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_T_exists_dividedPowers_of_comp_on_generators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
namespace GlobalTheory.SplitDP
theorem _root_.solution : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (P : Type) [CommRing P]
    [Algebra B P] (ε : P →ₐ[B] B) (𝔞 : Ideal P) (η : DividedPowers 𝔞), (∀ p, p ∈ 𝔞 ↔ ε p = 0) →
    ∃ θ : DividedPowers (J.map (algebraMap B P) ⊔ 𝔞), IsDPMorphism δ θ (algebraMap B P) ∧
      ∀ n, ∀ p ∈ 𝔞, θ.dpow n p = η.dpow n p := by
  intro B _ J δ P _ _ ε 𝔞 η h𝔞
  obtain ⟨θ, hθ⟩ := GlobalTheory.T.exists_dividedPowers_of_comp_on_generators P (J.map (algebraMap B P) ⊔ 𝔞) (th δ ε η) _ (isPreDividedPowers_th h𝔞)
    ext_eq_span (th_comp h𝔞)
  refine ⟨θ, ⟨le_sup_left, fun {n} a _ ↦ ?_⟩, fun n p hp ↦ ?_⟩
  · rw [hθ, th_algebraMap]
  · rw [hθ, th_of_mem h𝔞 hp]
end GlobalTheory.SplitDP
