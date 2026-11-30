-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.frobenius_zpow_apply_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:28:56.832121+00:00
-- url     : https://prove2.me/submissions/90beb695-4987-4354-ae91-036ec58bdfa8

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_f0.hex_b0.Thm_GroundTheory_LocalField_pow_eq_pow_of_natCast_eq
import Theorems.hex_fa.hex_b1.Thm_GroundTheory_LocalField_Padic_natCast_residueField_ne_zero
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_c4.hex_70.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionFrobenius_apply_of_pow_eq_one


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
theorem _root_.solution {m : ℕ} (hm : m.Coprime p) (r : ℤ)
    {ξ : maximalUnramifiedExtension ℚ_[p] Ω} (hξ : ξ ^ m = 1) :
    (maximalUnramifiedExtensionFrobenius ℚ_[p] Ω ^ r) ξ =
      ξ ^ (((ZMod.unitOfCoprime p hm.symm ^ r : (ZMod m)ˣ) : ZMod m)).val := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hp.out.one_lt.ne' ((Nat.coprime_zero_left p).1 hm)
  have : NeZero m := ⟨hm0⟩
  set F := maximalUnramifiedExtensionFrobenius ℚ_[p] Ω
  set e := ZMod.unitOfCoprime p hm.symm
  have he : ((e : (ZMod m)ˣ) : ZMod m) = p := ZMod.coe_unitOfCoprime p hm.symm
  have hF : ∀ η : maximalUnramifiedExtension ℚ_[p] Ω, η ^ m = 1 → F η = η ^ p := fun η hη => by
    rw [maximalUnramifiedExtensionFrobenius_apply_of_pow_eq_one
      (natCast_residueField_ne_zero p hm) hη, card_residueField]
  have hnat : ∀ (k : ℕ) (η : maximalUnramifiedExtension ℚ_[p] Ω), η ^ m = 1 →
      (F ^ k) η = η ^ (((e ^ k : (ZMod m)ˣ) : ZMod m)).val := by
    intro k
    induction k with
    | zero =>
      intro η hη
      rw [pow_zero, pow_zero, Units.val_one, AlgEquiv.one_apply]
      conv_lhs => rw [← pow_one η]
      exact pow_eq_pow_of_natCast_eq hη (by rw [ZMod.natCast_zmod_val, Nat.cast_one])
    | succ k ih =>
      intro η hη
      have hk : ((F ^ k) η) ^ m = 1 := by rw [← map_pow, hη, map_one]
      rw [pow_succ', AlgEquiv.mul_apply, hF _ hk, ih η hη, ← pow_mul]
      refine pow_eq_pow_of_natCast_eq hη ?_
      rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, pow_succ, Units.val_mul, he]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg r
  · rw [zpow_natCast, zpow_natCast]
    exact hnat k ξ hξ
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    set η := (F ^ k)⁻¹ ξ
    have hη : η ^ m = 1 := by rw [← map_pow, hξ, map_one]
    have hFη : (F ^ k) η = ξ := by
      change (F ^ k) ((F ^ k).symm ξ) = ξ
      exact AlgEquiv.apply_symm_apply _ ξ
    rw [← hFη, hnat k η hη, ← pow_mul]
    conv_lhs => rw [← pow_one η]
    refine pow_eq_pow_of_natCast_eq hη ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Nat.cast_one]
end GroundTheory.LocalField.Padic
