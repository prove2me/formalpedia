-- Prove2me | solution 1 for AutobidShopping.claim_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:36:32.622098+00:00
-- url     : https://prove2.me/submissions/46b3bf26-c816-4a24-b08a-6163d8972d3e

import Theorems.hex_f2.hex_7a.Thm_AutobidShopping_lemma_2
import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments

open AutobidShopping Filter Topology
private theorem layer {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) :
    welfare v c a = ∑ k : Fin K, (c k - ctr c (k+1)) *
      ∑ x ∈ topSet a (k+1), v x := by
  classical
  have coeff (t : ℕ) : (∑ k : Fin K, if t ≤ k.val then c k - ctr c (k+1) else 0) = ctr c t := by
    let f := fun j => ctr c (max t j)
    have step (k : Fin K) : (if t ≤ k.val then c k - ctr c (k+1) else 0) =
        f k - f (k+1) := by
      by_cases h : t ≤ k.val
      · simp only [if_pos h, f, max_eq_right h, max_eq_right (by omega : t ≤ k.val+1)]
        simp [ctr]
      · simp [f, h, max_eq_left (by omega : k.val ≤ t), max_eq_left (by omega : k.val+1 ≤ t)]
    simp_rw [step]
    rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
    simp only [f, max_eq_left (Nat.zero_le t)]
    rw [show ctr c (max t K) = 0 by simp [ctr]]
    simp
  unfold welfare bidderValue
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [topSet, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp a]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Equiv.symm_apply_apply, Nat.lt_succ_iff]
  rw [← coeff t]
  simp only [Finset.sum_mul, ite_mul, zero_mul]

theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (M : Mechanism) (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    optWelfare v c ≤ welfare v c a + revenue M c (uniformBids α v) a := by
  classical
  obtain ⟨o,ho,hr⟩ := lemma_2 v c hI M α hα a ha
  rw [← ho, layer v c o, layer v c a]
  apply le_trans _ (add_le_add_right hr _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left
  · let S := topSet a (k+1)
    let T := topSet o (k+1)
    change ∑ x ∈ T, v x ≤ ∑ x ∈ S, v x + ∑ x ∈ T \ S, v x
    rw [← Finset.sum_union (show Disjoint S (T \ S) by exact Finset.disjoint_left.mpr fun _ h hm => (Finset.mem_sdiff.mp hm).2 h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      by_cases h : x ∈ S <;> simp [h,hx]
    · exact fun x _ _ => hI.1 x
  · unfold ctr
    split
    · exact sub_nonneg.mpr (hI.2.2.1 (by exact Nat.le_succ _))
    · simpa using (hI.2.2.2 k).1
