-- Prove2me | solution 1 for GoodHypotheses.Proper.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:23:05.337261+00:00
-- url     : https://prove2.me/submissions/0c377a36-256f-4581-bc74-f5c42e9338ce

import Mathlib
import Definitions.hex_86.hex_9a.Def_GoodHypotheses_Proper_Proxies

open GoodHypotheses.Proper

namespace GoodHypotheses.Proper.QuantileAux

/-- If some index qualifies, `wQuantile` is the value of a qualifying index that is minimal
among qualifying values. -/
theorem wQuantile_spec {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ)
    (hne : ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i) :
    ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i ∧ wQuantile v w lam = v j ∧
      ∀ k, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v k), w i →
        wQuantile v w lam ≤ v k := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hS : ((Finset.univ.filter fun j =>
      lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i).image v).Nonempty :=
    ⟨v j₀, Finset.mem_image.2 ⟨j₀, by simpa using hj₀, rfl⟩⟩
  have hq : wQuantile v w lam = _ := dif_pos hS
  obtain ⟨j, hjmem, hjv⟩ := Finset.mem_image.1 (Finset.min'_mem _ hS)
  refine ⟨j, (Finset.mem_filter.1 hjmem).2, by rw [hq, hjv], fun k hk => ?_⟩
  rw [hq]
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨k, by simpa using hk, rfl⟩)

/-- With nonnegative weights summing to `1` and `lam ≤ 1`, some index qualifies
(one with the largest value has cumulative weight `1`). -/
theorem exists_qualifying {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ)
    (hw1 : ∑ i, w i = 1) (hlam1 : lam ≤ 1) :
    ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hw1
    norm_num at hw1
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ v hne
  refine ⟨j, ?_⟩
  rw [Finset.filter_true_of_mem (fun i _ => hj i (Finset.mem_univ i)), hw1]
  exact hlam1

/-- `wQuantile` of nonnegative values is nonnegative. -/
theorem wQuantile_nonneg {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ wQuantile v w lam := by
  unfold wQuantile
  dsimp only
  split_ifs with hS
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.min'_mem _ hS)
    rw [← hj]; exact hv j
  · exact le_rfl

/-- If some index qualifies and some value lies strictly below the quantile, then the total
weight strictly below the quantile is `< lam` (else the largest such value would qualify). -/
theorem sum_below_lt_of_nonempty {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hne : ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i)
    (hT : (Finset.univ.filter fun i => v i < wQuantile v w lam).Nonempty) :
    ∑ i ∈ Finset.univ.filter (fun i => v i < wQuantile v w lam), w i < lam := by
  obtain ⟨-, -, -, hmin⟩ := wQuantile_spec v w lam hne
  obtain ⟨k, hkT, hk⟩ := Finset.exists_max_image _ v hT
  by_contra H
  rw [not_lt] at H
  have hsub : Finset.univ.filter (fun i => v i < wQuantile v w lam) ⊆
      Finset.univ.filter (fun i => v i ≤ v k) := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hk i hi⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
  have := hmin k (H.trans hle)
  exact absurd (Finset.mem_filter.1 hkT).2 (not_lt.2 this)

/-- For `0 < lam`, the total weight strictly below the quantile is `< lam`. -/
theorem sum_below_lt {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ) (hw : ∀ i, 0 ≤ w i) (hlam : 0 < lam)
    (hne : ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i) :
    ∑ i ∈ Finset.univ.filter (fun i => v i < wQuantile v w lam), w i < lam := by
  by_cases hT : (Finset.univ.filter fun i => v i < wQuantile v w lam).Nonempty
  · exact sum_below_lt_of_nonempty v w lam hw hne hT
  · rw [Finset.not_nonempty_iff_eq_empty.1 hT, Finset.sum_empty]; exact hlam

/-- For `0 ≤ lam`, the total weight strictly below the quantile is `≤ lam`. -/
theorem sum_below_le {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ) (hw : ∀ i, 0 ≤ w i) (hlam : 0 ≤ lam)
    (hne : ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i) :
    ∑ i ∈ Finset.univ.filter (fun i => v i < wQuantile v w lam), w i ≤ lam := by
  by_cases hT : (Finset.univ.filter fun i => v i < wQuantile v w lam).Nonempty
  · exact (sum_below_lt_of_nonempty v w lam hw hne hT).le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hT, Finset.sum_empty]; exact hlam

end GoodHypotheses.Proper.QuantileAux

open GoodHypotheses.Proper.QuantileAux in
theorem solution {X : Type*} {n : ℕ} (h : Fin n → X → ℝ) (W : Fin n → ℝ) (lam : ℝ)
    (hh : ∀ i x, 0 ≤ h i x) (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∀ x, (1 - lam) * quantileProxy h W lam x ≤ mixture h W x := by
  intro x
  set v : Fin n → ℝ := fun i => h i x with hv
  have hne := exists_qualifying v W lam hW1 hlam1
  have hq0 : 0 ≤ wQuantile v W lam := wQuantile_nonneg v W lam (fun i => hh i x)
  have hbelow := sum_below_le v W lam hW0 hlam0 hne
  set q := wQuantile v W lam with hqdef
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q ≤ v i) W
  simp only [not_le] at hsplit
  rw [hW1] at hsplit
  have habove : 1 - lam ≤ ∑ i ∈ Finset.univ.filter (fun i => q ≤ v i), W i := by linarith
  have hterm : ∀ i, W i * (if q ≤ v i then q else 0) ≤ W i * v i := fun i => by
    split_ifs with hi
    · exact mul_le_mul_of_nonneg_left hi (hW0 i)
    · rw [mul_zero]; exact mul_nonneg (hW0 i) (hh i x)
  have hsum : ∑ i, W i * (if q ≤ v i then q else 0)
      = q * ∑ i ∈ Finset.univ.filter (fun i => q ≤ v i), W i := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  show (1 - lam) * q ≤ ∑ i, W i * v i
  calc (1 - lam) * q ≤ q * ∑ i ∈ Finset.univ.filter (fun i => q ≤ v i), W i := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left habove hq0
    _ = ∑ i, W i * (if q ≤ v i then q else 0) := hsum.symm
    _ ≤ ∑ i, W i * v i := Finset.sum_le_sum fun i _ => hterm i
