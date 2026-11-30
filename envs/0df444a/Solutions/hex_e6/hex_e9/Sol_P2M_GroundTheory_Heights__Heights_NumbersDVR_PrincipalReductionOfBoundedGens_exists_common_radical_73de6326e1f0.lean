-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_common_radical_73de6326e1f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:12.527393+00:00
-- url     : https://prove2.me/submissions/4a0e9150-7610-48b3-ad24-14edb95d1b28

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_40.hex_37.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_relation_878f0e6cfd2c
import Theorems.hex_b3.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f
import Theorems.hex_e2.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_pow_mem_pow_mul_e7c76fc03cc4
import Theorems.hex_f9.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_pow_00dbb9ca9e29
import Theorems.hex_a3.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_algebraMap_eq_zero_9272701f4401
import Theorems.hex_e0.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_eq_zero_98fecae06995
import Theorems.hex_b1.hex_38.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_relation_fe64b3f3e6b3
import Theorems.hex_a2.hex_81.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_form_mem_475ad1d652d5
import Theorems.hex_2f.hex_74.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_form_abb3a0487700

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
variable [IsNoetherianRing A]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {e : ℕ} (he : ∀ n : ℕ, (I ^ n).spanFinrank ≤ e) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) {a b : A} (ha : a ∈ I ^ p) (hb : b ∈ I ^ q) :
    ∃ m, 1 ≤ m ∧ ∃ c ∈ I ^ m,
      cls I p a ∈ (Ideal.span {cls I m c}).radical ∧ cls I q b ∈ (Ideal.span {cls I m c}).radical := by
  classical
  have ha' : a ^ q ∈ I ^ (p * q) := pow_mem_pow_mul ha q
  have hb' : b ^ p ∈ I ^ (p * q) := by rw [mul_comm]; exact pow_mem_pow_mul hb p
  have hX : cls I (p * q) (a ^ q) = cls I p a ^ q := (cls_pow ha q).symm
  have hY : cls I (p * q) (b ^ p) = cls I q b ^ p := by rw [cls_pow hb p, Nat.mul_comm q p]
  obtain ⟨c, ⟨i0, hi0⟩, hrel⟩ := exists_relation (he (p * q * e))
    (fun i : Fin (e + 1) => (a ^ q) ^ (i : ℕ) * (b ^ p) ^ (e - i)) (fun i => by
      have := form_mem ha' hb' e (fun j => if j = (i : ℕ) then 1 else 0)
      rw [Finset.sum_eq_single (i : ℕ) (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_range.2 i.2) h)] at this
      simpa using this)
  let r : ℕ → A := fun i => if h : i < e + 1 then c ⟨i, h⟩ else 0
  have hsum : ∑ i : Fin (e + 1), c i * ((a ^ q) ^ (i : ℕ) * (b ^ p) ^ (e - i)) =
      ∑ i ∈ Finset.range (e + 1), r i * (a ^ q) ^ i * (b ^ p) ^ (e - i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => r i * (a ^ q) ^ i * (b ^ p) ^ (e - i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r, dif_pos i.2, Fin.eta]
    ring
  have hrelF : cls I (p * q) (a ^ q) ^ 0 * ∑ i ∈ Finset.range (e + 1), algebraMap A (FibreCone I) (r i) *
      cls I (p * q) (a ^ q) ^ i * cls I (p * q) (b ^ p) ^ (e - i) = 0 := by
    rw [pow_zero, one_mul, ← cls_form ha' hb' e r, ← hsum]
    exact cls_eq_zero hrel
  have hunit : ∀ i, IsUnit (algebraMap A (FibreCone I) (r i)) ∨ algebraMap A (FibreCone I) (r i) = 0 := by
    intro i
    by_cases h : r i ∈ maximalIdeal A
    · exact Or.inr (algebraMap_eq_zero h)
    · exact Or.inl ((IsLocalRing.notMem_maximalIdeal.1 h).map _)
  have hex : ∃ i ≤ e, IsUnit (algebraMap A (FibreCone I) (r i)) := by
    refine ⟨i0, Nat.lt_succ_iff.mp i0.2, ?_⟩
    have : r i0 = c i0 := by simp only [r, dif_pos i0.2, Fin.eta]
    rw [this]
    exact (IsLocalRing.notMem_maximalIdeal.1 hi0).map _
  obtain ⟨D', s, -, h1, h2⟩ := exists_radical_of_relation (cls I (p * q) (a ^ q))
    (cls I (p * q) (b ^ p)) e 0 _ hunit hex hrelF
  have hform := form_mem ha' hb' D' (fun i => r (i + s))
  have hw2 : b ^ p * ∑ i ∈ Finset.range (D' + 1), r (i + s) * (a ^ q) ^ i * (b ^ p) ^ (D' - i) ∈
      I ^ (p * q * (D' + 1)) := by
    rw [mul_add, mul_one, add_comm, pow_add]
    exact Ideal.mul_mem_mul hb' hform
  have hw : cls I (p * q * (D' + 1)) ((a ^ q) ^ (D' + 1) +
      b ^ p * ∑ i ∈ Finset.range (D' + 1), r (i + s) * (a ^ q) ^ i * (b ^ p) ^ (D' - i)) =
      cls I (p * q) (a ^ q) ^ (D' + 1) + cls I (p * q) (b ^ p) * ∑ i ∈ Finset.range (D' + 1),
        algebraMap A (FibreCone I) (r (i + s)) * cls I (p * q) (a ^ q) ^ i * cls I (p * q) (b ^ p) ^ (D' - i) := by
    rw [cls_add (pow_mem_pow_mul ha' _) hw2, ← cls_pow ha', show p * q * (D' + 1) = p * q + p * q * D' by ring,
      ← cls_mul hb' hform, cls_form ha' hb' D' (fun i => r (i + s))]
  refine ⟨p * q * (D' + 1), ?_, _, Ideal.add_mem _ (pow_mem_pow_mul ha' _) hw2, ?_, ?_⟩
  · have := Nat.mul_le_mul (Nat.mul_le_mul hp hq) (Nat.le_add_left 1 D')
    simpa using this
  · rw [hw]
    obtain ⟨k, hk⟩ := h1
    exact ⟨q * k, by rw [pow_mul, ← hX]; exact hk⟩
  · rw [hw]
    obtain ⟨k, hk⟩ := h2
    exact ⟨p * k, by rw [pow_mul, ← hY]; exact hk⟩
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
