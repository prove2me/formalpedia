-- Prove2me | solution 1 for GlobalTheory.TorsRecov.sum_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:40:47.966158+00:00
-- url     : https://prove2.me/submissions/ab45ae71-cce3-4de6-bbf4-3dba6e5da69b

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_17.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FinsuppEqZeroOfSumTorsionCharactersEqZero
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffRecoveryByTorsionAverages
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_TorsRecov_card_tors
import Theorems.hex_fe.hex_94.Thm_GlobalTheory_exists_eq_add_nsmul_of_torsion_characters_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsRecov
open Classical
namespace GlobalTheory.TorsRecov
theorem _root_.solution (F X : Type) [Field F] [IsAlgClosed F] [CharZero F] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (N : ℕ) (hN : 0 < N)
    [Fintype {t : Multiplicative X →* Fˣ // t ^ N = 1}] (α β : X) :
    ∑ t : {t : Multiplicative X →* Fˣ // t ^ N = 1},
      ((t.1 (Multiplicative.ofAdd β))⁻¹).val * (t.1 (Multiplicative.ofAdd α)).val =
      if ∃ z, α = β + N • z then (N : F) ^ Module.finrank ℤ X else 0 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero (N : F) := ⟨by exact_mod_cast hN.ne'⟩
  split_ifs with h
  · obtain ⟨z, rfl⟩ := h
    rw [Finset.sum_congr rfl (g := fun _ => (1 : F))]
    · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_tors F X N hN]
      simp
    · intro t _
      rw [ofAdd_add, map_mul, ofAdd_nsmul, map_pow, ← MonoidHom.pow_apply, t.2]
      simp
  · obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F N
    have : ∃ t₀ : Multiplicative X →* Fˣ, t₀ ^ N = 1 ∧
        t₀ (Multiplicative.ofAdd α) ≠ t₀ (Multiplicative.ofAdd β) := by
      by_contra hc
      push_neg at hc
      exact h (GlobalTheory.exists_eq_add_nsmul_of_torsion_characters_eq F X N ζ hN hζ α β hc)
    obtain ⟨t₀, h₀, hne⟩ := this
    have h₀' : t₀⁻¹ ^ N = 1 := by rw [inv_pow, h₀, inv_one]
    let e : {t : Multiplicative X →* Fˣ // t ^ N = 1} ≃ {t : Multiplicative X →* Fˣ // t ^ N = 1} :=
      { toFun := fun t => ⟨t₀ * t.1, by rw [mul_pow, h₀, t.2, mul_one]⟩
        invFun := fun t => ⟨t₀⁻¹ * t.1, by rw [mul_pow, h₀', t.2, mul_one]⟩
        left_inv := fun t => Subtype.ext (inv_mul_cancel_left _ _)
        right_inv := fun t => Subtype.ext (mul_inv_cancel_left _ _) }
    set s := ∑ t : {t : Multiplicative X →* Fˣ // t ^ N = 1},
      ((t.1 (Multiplicative.ofAdd β))⁻¹).val * (t.1 (Multiplicative.ofAdd α)).val with hs
    have h1 : s = (((t₀ (Multiplicative.ofAdd β))⁻¹).val * (t₀ (Multiplicative.ofAdd α)).val) * s := by
      conv_lhs => rw [hs, ← e.sum_comp]
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [e, Equiv.coe_fn_mk, MonoidHom.mul_apply, mul_inv, Units.val_mul]
      ring
    by_contra hs0
    apply hne
    have h2 : ((t₀ (Multiplicative.ofAdd β))⁻¹).val * (t₀ (Multiplicative.ofAdd α)).val = 1 :=
      mul_right_cancel₀ hs0 (by rw [← h1, one_mul])
    rw [← Units.val_mul, Units.val_eq_one, inv_mul_eq_one] at h2
    exact h2.symm
end GlobalTheory.TorsRecov
