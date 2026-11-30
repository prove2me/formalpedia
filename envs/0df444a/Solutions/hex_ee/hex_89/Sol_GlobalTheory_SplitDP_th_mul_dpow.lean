-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_mul_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:38:52.826595+00:00
-- url     : https://prove2.me/submissions/0471c752-8669-4965-9c0c-d044e4c17556

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_f7.hex_13.Thm_GlobalTheory_SplitDP_conv_mul_choose
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_SplitDP_sub_mem_aug
import Theorems.hex_61.hex_5c.Thm_GlobalTheory_SplitDP_mem_ext_iff
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (m n : ℕ) (x : P)
    (hx : x ∈ J.map (algebraMap B P) ⊔ 𝔞) :
    th δ ε η m x * th δ ε η n x = ((m + n).choose m : P) * th δ ε η (m + n) x := by
  have hu := (mem_ext_iff h𝔞 x).1 hx
  refine conv_mul_choose (fun k ↦ algebraMap B P (δ.dpow k (ε x)))
    (fun k ↦ η.dpow k (x - algebraMap B P (ε x))) (fun a c ↦ ?_) (fun b d ↦ ?_) m n
  · beta_reduce
    rw [← map_mul, δ.mul_dpow hu, map_mul, map_natCast]
  · exact η.mul_dpow (sub_mem_aug h𝔞 x)
end GlobalTheory.SplitDP
