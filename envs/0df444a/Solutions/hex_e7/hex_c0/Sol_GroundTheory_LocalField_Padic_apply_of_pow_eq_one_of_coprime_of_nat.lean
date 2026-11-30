-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_coprime_of_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:56:44.187141+00:00
-- url     : https://prove2.me/submissions/bbd417cc-bacf-4796-8e69-79f944c3729a

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_f0.hex_b0.Thm_GroundTheory_LocalField_pow_eq_pow_of_natCast_eq
import Theorems.hex_3e.hex_a5.Thm_GroundTheory_LocalField_Padic_apply_of_pow_eq_one_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution (x : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (r : ℕ)
    (hx : (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ r) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : (σ : TopologicalAbelianization (Ω ≃ₐ[ℚ_[p]] Ω)) = localReciprocityLimit ℚ_[p] Ω x)
    {m : ℕ} (hm : m.Coprime p) {ζ : Ω} (hζ : ζ ^ m = 1) :
    σ ζ = ζ ^ (p ^ r) := by
  have hm0 : m ≠ 0 := fun h => by
    subst h
    exact hp.out.one_lt.ne' ((Nat.coprime_zero_left p).1 hm)
  have : NeZero m := ⟨hm0⟩
  rw [apply_of_pow_eq_one_of_coprime p x u r (by rw [hx, zpow_natCast]) hσ hm hζ]
  refine pow_eq_pow_of_natCast_eq hζ ?_
  rw [ZMod.natCast_zmod_val, zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
    Nat.cast_pow]
end GroundTheory.LocalField.Padic
