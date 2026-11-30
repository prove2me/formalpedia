-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:55.621597+00:00
-- url     : https://prove2.me/submissions/f8bedf8a-a200-40bd-b124-92667baeb7f9

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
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
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (n : ℕ) (x : P) (hx : x ∉ J.map (algebraMap B P) ⊔ 𝔞) :
    th δ ε η n x = 0 := by
  rw [mem_ext_iff h𝔞] at hx
  refine sum_eq_zero fun p _ ↦ ?_
  rw [δ.dpow_null hx, map_zero, zero_mul]
end GlobalTheory.SplitDP
