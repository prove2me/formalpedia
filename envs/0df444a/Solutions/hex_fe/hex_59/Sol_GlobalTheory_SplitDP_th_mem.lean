-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:48.198967+00:00
-- url     : https://prove2.me/submissions/ad1f8982-53b9-495c-bc5d-36c2eb3c4ff8

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_SplitDP_sub_mem_aug
import Theorems.hex_61.hex_5c.Thm_GlobalTheory_SplitDP_mem_ext_iff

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
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (n : ℕ) (hn : n ≠ 0) (x : P)
    (hx : x ∈ J.map (algebraMap B P) ⊔ 𝔞) : th δ ε η n x ∈ J.map (algebraMap B P) ⊔ 𝔞 := by
  have hu := (mem_ext_iff h𝔞 x).1 hx
  refine Ideal.sum_mem _ fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : p.1 = 0
  · exact Ideal.mul_mem_left _ _
      (Ideal.mem_sup_right (η.dpow_mem (by omega) (sub_mem_aug h𝔞 x)))
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (δ.dpow_mem h1 hu)))
end GlobalTheory.SplitDP
