-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_generator_torsionBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:47:06.533606+00:00
-- url     : https://prove2.me/submissions/6270dcf2-92e2-4281-98d4-c4ecf35e39fe

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_ca.hex_7a.Thm_GroundTheory_LocalField_FormalGroup_card_quotient_span_pow
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
variable {M : Type*} [AddCommGroup M] [Module 𝒪[K] M]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π)
    (hcard : ∀ k, Nat.card (Submodule.torsionBy 𝒪[K] M (π ^ k)) = Nat.card 𝓀[K] ^ k) (n : ℕ) :
    ∃ l : M, l ∈ Submodule.torsionBy 𝒪[K] M (π ^ n) ∧
      (∀ a : 𝒪[K], a • l = 0 ↔ a ∈ Ideal.span {π ^ n}) ∧
      ∀ m ∈ Submodule.torsionBy 𝒪[K] M (π ^ n), ∃ a : 𝒪[K], a • l = m := by
  cases n with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun a => by simp, fun m hm => ⟨0, ?_⟩⟩
    rw [Submodule.mem_torsionBy_iff, pow_zero, one_smul] at hm
    rw [hm, smul_zero]
  | succ m =>
    have hq := one_lt_card_residueField' K
    set T := Submodule.torsionBy 𝒪[K] M (π ^ (m + 1))
    have hle : Submodule.torsionBy 𝒪[K] M (π ^ m) ≤ T :=
      Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow π m.le_succ)
    have hfin : Finite T := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    obtain ⟨l, hlT, hlm⟩ : ∃ l ∈ T, l ∉ Submodule.torsionBy 𝒪[K] M (π ^ m) := by
      by_contra! h
      have heq : T = Submodule.torsionBy 𝒪[K] M (π ^ m) := le_antisymm h hle
      have := hcard (m + 1)
      change Nat.card T = _ at this
      rw [heq, hcard m] at this
      exact absurd this (Nat.pow_lt_pow_right hq m.lt_succ_self).ne
    have hann : ∀ a : 𝒪[K], a • l = 0 ↔ a ∈ Ideal.span {π ^ (m + 1)} := by
      intro a
      constructor
      · intro ha
        by_cases ha0 : a = 0
        · rw [ha0]
          exact Ideal.zero_mem _
        obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
        by_cases hk : m + 1 ≤ k
        · rw [Ideal.mem_span_singleton]
          exact Dvd.dvd.mul_left (pow_dvd_pow π hk) _
        · exfalso
          refine hlm ?_
          rw [Submodule.mem_torsionBy_iff]
          have hk' : π ^ k • l = 0 := by
            have : (↑u⁻¹ : 𝒪[K]) • ((↑u * π ^ k) • l) = 0 := by rw [ha, smul_zero]
            rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at this
          have : π ^ m = π ^ (m - k) * π ^ k := by
            rw [← pow_add]
            congr 1
            omega
          rw [this, mul_smul, hk', smul_zero]
      · intro ha
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        rw [mul_smul, (Submodule.mem_torsionBy_iff _ _).mp hlT, smul_zero]
    refine ⟨l, hlT, hann, fun x hx => ?_⟩
    let ψ : 𝒪[K] →ₗ[𝒪[K]] T :=
      (LinearMap.toSpanSingleton 𝒪[K] M l).codRestrict T fun a => T.smul_mem a hlT
    have hker : LinearMap.ker ψ = Ideal.span {π ^ (m + 1)} := by
      ext a
      rw [LinearMap.mem_ker, ← hann a]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have hcardr : Nat.card (LinearMap.range ψ) = Nat.card T := by
      rw [← Nat.card_congr (LinearMap.quotKerEquivRange ψ).toEquiv, hker,
        card_quotient_span_pow hπ, hcard]
    have hbij := (Subtype.val_injective : Function.Injective
      (Subtype.val : LinearMap.range ψ → T)).bijective_of_nat_card_le hcardr.ge
    obtain ⟨⟨_, ⟨a, rfl⟩⟩, hr⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨a, congrArg Subtype.val hr⟩
end GroundTheory.LocalField.FormalGroup
