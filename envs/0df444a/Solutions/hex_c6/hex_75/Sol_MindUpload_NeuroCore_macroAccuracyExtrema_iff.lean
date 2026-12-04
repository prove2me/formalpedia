-- Prove2me | solution 1 for MindUpload.NeuroCore.macroAccuracyExtrema_iff
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:16:17.290587+00:00
-- url     : https://prove2.me/submissions/be68018a-e70f-426e-a390-6905e9e65b54

import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (c w x : I → ℤ) (hx0 : ∀ i, 0 ≤ x i) (hxc : ∀ i, x i ≤ c i) :
    ((∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
       (∑ i, y i) = (∑ i, x i) →
       (∑ i, w i * y i) ≤ (∑ i, w i * x i)) ↔
    (∀ i j, 0 < x i → x j < c j → w j ≤ w i)) ∧
    ((∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
       (∑ i, y i) = (∑ i, x i) →
       (∑ i, w i * x i) ≤ (∑ i, w i * y i)) ↔
    (∀ i j, 0 < x i → x j < c j → w i ≤ w j)) := by
  let e : I → I → ℤ := fun i k => if k = i then 1 else 0
  have sum_e : ∀ i : I, ∑ k, e i k = 1 := by
    intro i
    simp [e]
  have sum_we : ∀ (w' : I → ℤ) (i : I), ∑ k, w' k * e i k = w' i := by
    intro w' i
    simp [e, mul_ite]
  have fwd : ∀ (w' : I → ℤ),
      (∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
        (∑ i, y i) = (∑ i, x i) → (∑ i, w' i * y i) ≤ (∑ i, w' i * x i)) →
      ∀ i j, 0 < x i → x j < c j → w' j ≤ w' i := by
    intro w' h i j hxi hxj
    by_cases hij : i = j
    · rw [hij]
    · let y : I → ℤ := fun k => x k + e j k - e i k
      have yi : y i = x i - 1 := by simp [y, e, hij]
      have yj : y j = x j + 1 := by
        simp [y, e, hij, Ne.symm hij]
      have yk : ∀ k, k ≠ i → k ≠ j → y k = x k := by
        intro k hki hkj; simp [y, e, hki, hkj]
      have hy0 : ∀ k, 0 ≤ y k := by
        intro k
        by_cases hki : k = i
        · rw [hki, yi]; linarith
        · by_cases hkj : k = j
          · rw [hkj, yj]; linarith [hx0 j]
          · rw [yk k hki hkj]; exact hx0 k
      have hyc : ∀ k, y k ≤ c k := by
        intro k
        by_cases hki : k = i
        · rw [hki, yi]; linarith [hxc i]
        · by_cases hkj : k = j
          · rw [hkj, yj]; linarith
          · rw [yk k hki hkj]; exact hxc k
      have hysum : ∑ k, y k = ∑ k, x k := by
        simp only [y]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_e j, sum_e i]
        ring
      have hobj : ∑ k, w' k * y k = ∑ k, w' k * x k + (w' j - w' i) := by
        simp only [y]
        have hterm : ∀ k, w' k * (x k + e j k - e i k)
            = w' k * x k + w' k * e j k - w' k * e i k := by
          intro k; ring
        simp only [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_we w' j, sum_we w' i]
        ring
      have hh := h y hy0 hyc hysum
      rw [hobj] at hh
      linarith
  have bwd : ∀ (w' : I → ℤ),
      (∀ i j, 0 < x i → x j < c j → w' j ≤ w' i) →
      ∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
        (∑ i, y i) = (∑ i, x i) → (∑ i, w' i * y i) ≤ (∑ i, w' i * x i) := by
    intro w' hmono
    have main : ∀ n : ℕ, ∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
        (∑ i, y i) = (∑ i, x i) → (∑ i, (y i - x i).toNat) = n →
        (∑ i, w' i * y i) ≤ (∑ i, w' i * x i) := by
      intro n
      exact Nat.strong_induction_on n (fun n ih => by
        intro y hy0 hyc hyx hM
        by_cases hn : n = 0
        · have hM0 : ∑ k, (y k - x k).toNat = 0 := by rw [hM, hn]
          have hle : ∀ k, y k ≤ x k := by
            intro k
            have hk : (y k - x k).toNat = 0 :=
              Finset.sum_eq_zero_iff.mp hM0 k (Finset.mem_univ k)
            have h2 : y k - x k ≤ 0 := Int.toNat_eq_zero.mp hk
            linarith
          have hyx' : y = x := by
            have hsum : ∑ k, (x k - y k) = 0 := by
              rw [Finset.sum_sub_distrib, hyx]
              ring
            have h1 : ∀ k ∈ (Finset.univ : Finset I), 0 ≤ x k - y k :=
              fun k _ => by linarith [hle k]
            have hzero : ∀ k, x k - y k = 0 := by
              intro k
              exact (Finset.sum_eq_zero_iff_of_nonneg h1).mp hsum k (Finset.mem_univ k)
            funext k
            have hk := hzero k
            linarith
          rw [hyx']
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
          have hexj : ∃ j, x j < y j := by
            by_contra h
            push_neg at h
            have hzero : ∑ k, (y k - x k).toNat = 0 := by
              apply Finset.sum_eq_zero
              intro k _
              exact Int.toNat_eq_zero.mpr (by linarith [h k])
            omega
          obtain ⟨j, hxj⟩ := hexj
          have hexi : ∃ i, y i < x i := by
            by_contra h
            push_neg at h
            have hlt : ∑ k, (x k - y k) < 0 := by
              have h1 : ∀ k ∈ (Finset.univ : Finset I), (x k - y k) ≤ 0 :=
                fun k _ => by linarith [h k]
              have h2 : ∃ k ∈ (Finset.univ : Finset I), x k - y k < 0 :=
                ⟨j, Finset.mem_univ j, by linarith⟩
              simpa using Finset.sum_lt_sum h1 h2
            have hsum2 : ∑ k, (x k - y k) = 0 := by
              rw [Finset.sum_sub_distrib, hyx]
              ring
            linarith
          obtain ⟨i, hxi⟩ := hexi
          have hxi0 : 0 < x i := by linarith [hy0 i]
          have hxjc : x j < c j := by linarith [hyc j]
          have hij : i ≠ j := by intro h; rw [h] at hxi; linarith
          have hw : w' j ≤ w' i := hmono i j hxi0 hxjc
          let y' : I → ℤ := fun k => y k + e i k - e j k
          have hy'i : y' i = y i + 1 := by simp [y', e, hij]
          have hy'j : y' j = y j - 1 := by simp [y', e, hij, Ne.symm hij]
          have hy'k : ∀ k, k ≠ i → k ≠ j → y' k = y k := by
            intro k hki hkj; simp [y', e, hki, hkj]
          have hy'0 : ∀ k, 0 ≤ y' k := by
            intro k
            by_cases hki : k = i
            · rw [hki, hy'i]; linarith [hy0 i]
            · by_cases hkj : k = j
              · rw [hkj, hy'j]; linarith [hxj, hx0 j]
              · rw [hy'k k hki hkj]; exact hy0 k
          have hy'c : ∀ k, y' k ≤ c k := by
            intro k
            by_cases hki : k = i
            · rw [hki, hy'i]; linarith [hxc i]
            · by_cases hkj : k = j
              · rw [hkj, hy'j]; linarith [hyc j]
              · rw [hy'k k hki hkj]; exact hyc k
          have hy'sum : ∑ k, y' k = ∑ k, x k := by
            have h1 : ∑ k, y' k = ∑ k, y k := by
              simp only [y']
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_e i, sum_e j]
              ring
            rw [h1, hyx]
          have hy'j' : y' j - x j = (y j - x j) - 1 := by rw [hy'j]; ring
          have hpoint : ∀ k, (y k - x k).toNat
              = (y' k - x k).toNat + (if k = j then 1 else 0) := by
            intro k
            by_cases hkj : k = j
            · rw [hkj]
              rw [hy'j']
              have hdj : 0 < y j - x j := by linarith
              simp
              omega
            · by_cases hki : k = i
              · rw [hki]
                have e1 : (y' i - x i).toNat = 0 := by rw [hy'i]; omega
                have e2 : (y i - x i).toNat = 0 := by omega
                rw [e1, e2]
                simp [hij]
              · rw [hy'k k hki hkj]
                simp [hkj]
          have hMdec : ∑ k, (y' k - x k).toNat + 1 = ∑ k, (y k - x k).toNat := by
            calc ∑ k, (y' k - x k).toNat + 1
                = ∑ k, (y' k - x k).toNat + ∑ k, (if k = j then 1 else 0) := by
                    simp
              _ = ∑ k, ((y' k - x k).toNat + (if k = j then 1 else 0)) := by
                    rw [Finset.sum_add_distrib]
              _ = ∑ k, (y k - x k).toNat := by
                    apply Finset.sum_congr rfl
                    intro k _
                    rw [hpoint k]
          have hMlt : ∑ k, (y' k - x k).toNat < n := by
            rw [← hM]
            omega
          have hIH := ih (∑ k, (y' k - x k).toNat) hMlt y' hy'0 hy'c hy'sum rfl
          have hobj : ∑ k, w' k * y' k = ∑ k, w' k * y k + (w' i - w' j) := by
            simp only [y']
            have hterm : ∀ k, w' k * (y k + e i k - e j k)
                = w' k * y k + w' k * e i k - w' k * e j k := by
              intro k; ring
            simp only [hterm]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_we w' i, sum_we w' j]
            ring
          rw [hobj] at hIH
          linarith)
    intro y hy0 hyc hyx
    exact main (∑ i, (y i - x i).toNat) y hy0 hyc hyx rfl
  constructor
  · constructor
    · intro h
      exact fwd w h
    · intro hmono
      exact bwd w hmono
  · constructor
    · intro h i j hxi hxj
      have h' : ∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
          (∑ i, y i) = (∑ i, x i) →
          (∑ i, (fun i => -w i) i * y i) ≤ (∑ i, (fun i => -w i) i * x i) := by
        intro y hy0 hyc hyx
        have hh := h y hy0 hyc hyx
        have e1 : ∑ i, (fun i => -w i) i * y i = -∑ i, w i * y i := by
          simp only [neg_mul, Finset.sum_neg_distrib]
        have e2 : ∑ i, (fun i => -w i) i * x i = -∑ i, w i * x i := by
          simp only [neg_mul, Finset.sum_neg_distrib]
        linarith
      have hh := fwd (fun i => -w i) h' i j hxi hxj
      have hh' : -w j ≤ -w i := hh
      linarith
    · intro hmono y hy0 hyc hyx
      have h' : ∀ i j, 0 < x i → x j < c j → (fun i => -w i) j ≤ (fun i => -w i) i := by
        intro i j hxi hxj
        show -w j ≤ -w i
        linarith [hmono i j hxi hxj]
      have hh := bwd (fun i => -w i) h' y hy0 hyc hyx
      have e1 : ∑ i, (fun i => -w i) i * y i = -∑ i, w i * y i := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      have e2 : ∑ i, (fun i => -w i) i * x i = -∑ i, w i * x i := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      rw [e1, e2] at hh
      linarith
