-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.bijective_twistOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:44.186723+00:00
-- url     : https://prove2.me/submissions/86484656-a160-4a9b-9d4d-cc91f7bd4c7b

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_00.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_exists_eq_zero_of_approx
import Theorems.hex_6a.hex_33.Thm_GroundTheory_LocalField_FormalGroup_mem_maximalIdeal_pow_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  (σ : B →ₐ[A] B)
omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution [IsAdicComplete (maximalIdeal B) B] {π : A}
    (hπB : Irreducible (algebraMap A B π)) {v : B} (hv : IsUnit v) {d : ℕ} (hd : 2 ≤ d) :
    Function.Bijective (twistOp (σ : B →+* B) v (algebraMap A B π) d) := by
  set ϖ := algebraMap A B π
  have hσc : ∀ x, (σ : B →+* B) x = σ x := fun _ => rfl
  have hσϖ : ∀ (n : ℕ) (t : B), σ (ϖ ^ n * t) = ϖ ^ n * σ t := by
    intro n t
    rw [map_mul, map_pow, AlgHom.commutes]
  have hadd : ∀ x y, twistOp (σ : B →+* B) v ϖ d x - twistOp (σ : B →+* B) v ϖ d y =
      twistOp (σ : B →+* B) v ϖ d (x - y) := by
    intro x y
    simp only [twistOp, map_sub]
    ring
  have hpow : ϖ ^ (d - 1) = ϖ ^ (d - 2) * ϖ := by
    rw [← pow_succ]
    congr 1
    omega
  constructor
  · intro x y hxy
    rw [← sub_eq_zero]
    by_contra hz0
    have hz : v * (x - y) = ϖ ^ (d - 1) * σ (x - y) := by
      have := hadd x y
      rw [hxy, sub_self] at this
      simp only [twistOp, hσc] at this
      linear_combination -this
    obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz0 hπB
    rw [hw, map_mul, map_pow, AlgHom.commutes] at hz
    have h1 : v * w = ϖ ^ (d - 1) * σ w :=
      mul_right_cancel₀ (pow_ne_zero n hπB.ne_zero) (by linear_combination hz)
    have hunit : IsUnit (ϖ ^ (d - 1) * σ w) := h1 ▸ hv.mul w.isUnit
    have hdvd : ϖ ∣ ϖ ^ (d - 1) * σ w := by
      rw [hpow, mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact hπB.not_isUnit (isUnit_of_dvd_unit hdvd hunit)
  · intro c
    obtain ⟨x, hx, -⟩ := exists_eq_zero_of_approx (maximalIdeal B)
      (fun x => twistOp (σ : B →+* B) v ϖ d x - c)
      (fun n x y hxy => by
        rw [mem_maximalIdeal_pow_iff hπB] at hxy ⊢
        obtain ⟨t, ht⟩ := hxy
        refine ⟨v * t - ϖ ^ (d - 1) * σ t, ?_⟩
        have : x = y + ϖ ^ n * t := by rw [← ht]; ring
        simp only [twistOp, hσc, this, map_add, hσϖ]
        ring)
      (fun n x hx => by
        rw [mem_maximalIdeal_pow_iff hπB] at hx
        obtain ⟨w, hw⟩ := hx
        obtain ⟨v', hv'⟩ := hv.exists_right_inv
        refine ⟨x - ϖ ^ n * (v' * w), ?_, ?_⟩
        · rw [mem_maximalIdeal_pow_iff hπB]
          exact ⟨-(v' * w), by ring⟩
        · rw [mem_maximalIdeal_pow_iff hπB]
          refine ⟨ϖ ^ (d - 2) * σ (v' * w), ?_⟩
          simp only [twistOp, hσc, map_sub, hσϖ] at hw ⊢
          linear_combination hw - ϖ ^ n * w * hv' + ϖ ^ n * σ (v' * w) * hpow)
      (m := 0) (x₀ := 0) (by simp)
    exact ⟨x, sub_eq_zero.1 hx⟩
end GroundTheory.LocalField.FormalGroup
