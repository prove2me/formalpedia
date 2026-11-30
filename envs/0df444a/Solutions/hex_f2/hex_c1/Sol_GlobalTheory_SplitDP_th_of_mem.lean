-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:40:24.064093+00:00
-- url     : https://prove2.me/submissions/40f53564-cb89-4886-80e4-476e5ab0a55b

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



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
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) {y : P} (hy : y ∈ 𝔞) (n : ℕ) :
    th δ ε η n y = η.dpow n y := by
  simp only [th, (h𝔞 y).1 hy, map_zero, sub_zero]
  rw [sum_eq_single (0, n)]
  · rw [δ.dpow_zero J.zero_mem, map_one, one_mul]
  · intro p hp hne
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simp only; omega))
    rw [δ.dpow_eval_zero this, map_zero, zero_mul]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (zero_add n)) h
end GlobalTheory.SplitDP
