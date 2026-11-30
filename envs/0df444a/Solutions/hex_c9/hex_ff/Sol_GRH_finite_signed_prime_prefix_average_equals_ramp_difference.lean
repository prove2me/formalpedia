-- Prove2me | solution 1 for GRH.finite_signed_prime_prefix_average_equals_ramp_difference
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T05:11:04.148631+00:00
-- url     : https://prove2.me/submissions/30af6292-3014-4b31-9fba-239221884e27

import Mathlib
open Finset

private noncomputable def prefixAverage (f : ℕ → ℝ) (k M : ℕ) : ℝ :=
  (k:ℝ) * ∑ n ∈ Ico k M, (∑ i ∈ range (n+1), f i) / ((n:ℝ)*((n:ℝ)+1))

private noncomputable def weightedSum (f : ℕ → ℝ) (k M : ℕ) : ℝ :=
  ∑ i ∈ range (M+1), f i * ((k:ℝ)/(max k i:ℕ) - (k:ℝ)/M)

private lemma exchange (f : ℕ → ℝ) (k M : ℕ) (hk : 1 ≤ k) (h : k ≤ M) :
    prefixAverage f k M = weightedSum f k M := by
  induction M,h using Nat.le_induction with
  | base =>
    simp only [prefixAverage,Ico_self,sum_empty,mul_zero,weightedSum]
    symm
    apply sum_eq_zero
    intro i hi
    rw [max_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hi)),sub_self,mul_zero]
  | succ m hm ih =>
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have delta (i : ℕ) :
        f i*((k:ℝ)/(max k i:ℕ)-(k:ℝ)/((m:ℝ)+1)) =
          f i*((k:ℝ)/(max k i:ℕ)-(k:ℝ)/m) + f i*((k:ℝ)/m-(k:ℝ)/((m:ℝ)+1)) := by ring
    unfold prefixAverage weightedSum at ih ⊢
    rw [sum_Ico_succ_top hm,sum_range_succ (fun i : ℕ =>
      f i*((k:ℝ)/(max k i:ℕ)-(k:ℝ)/((m+1:ℕ):ℝ))) (m+1)]
    simp only [max_eq_right (hm.trans (Nat.le_succ m)),Nat.cast_succ,sub_self,mul_zero,add_zero]
    rw [mul_add,ih]
    simp_rw [delta]
    rw [sum_add_distrib,←sum_mul]
    congr 1
    field_simp <;> ring

private noncomputable def ramp (f : ℕ → ℝ) (d : ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ range (k+1), f i * max ((k:ℝ)/i-1) 0) + (k:ℝ)*d

private lemma extend (f : ℕ → ℝ) {k M : ℕ} (h : k ≤ M) :
    (∑ i ∈ range (k+1), f i * max ((k:ℝ)/i-1) 0) =
      ∑ i ∈ range (M+1), f i * max ((k:ℝ)/i-1) 0 := by
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  have hki : k < i := by simp only [mem_range,not_lt] at hi; omega
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt hki
  have hle : (k:ℝ)/i ≤ 1 := (div_le_one hi0).mpr (by exact_mod_cast hki.le)
  simp [max_eq_right (sub_nonpos.mpr hle)]

private lemma boundary (f : ℕ → ℝ) (hf : f 0 = 0) (d : ℝ) (k M : ℕ)
    (hk : 1 ≤ k) (h : k ≤ M) :
    ramp f d k + weightedSum f k M = ((k:ℝ)/M)*ramp f d M := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have e (i : ℕ) (hi : i ∈ range (M+1)) :
      f i*max ((k:ℝ)/i-1) 0 + f i*((k:ℝ)/(max k i:ℕ)-(k:ℝ)/M) =
        ((k:ℝ)/M)*(f i*max ((M:ℝ)/i-1) 0) := by
    by_cases hi0 : i = 0
    · simp [hi0,hf]
    have ip : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hMi : 1 ≤ (M:ℝ)/i := (one_le_div ip).mpr (by exact_mod_cast hiM)
    rw [max_eq_left (sub_nonneg.mpr hMi)]
    by_cases hik : i ≤ k
    · have hki : 1 ≤ (k:ℝ)/i := (one_le_div ip).mpr (by exact_mod_cast hik)
      rw [max_eq_left (sub_nonneg.mpr hki),max_eq_left hik]
      field_simp <;> ring
    · have hki : k ≤ i := (Nat.le_of_not_ge hik)
      have hki' : (k:ℝ)/i ≤ 1 := (div_le_one ip).mpr (by exact_mod_cast hki)
      rw [max_eq_right (sub_nonpos.mpr hki'),max_eq_right hki]
      field_simp <;> ring
  unfold ramp weightedSum
  rw [extend f h,mul_add,mul_sum]
  have sums := sum_congr (s₁:=range (M+1)) rfl e
  rw [sum_add_distrib] at sums
  have lin : (k:ℝ)/M*((M:ℝ)*d) = (k:ℝ)*d := by field_simp
  linarith only [sums,lin]

theorem solution (f : ℕ → ℝ) (hf : f 0 = 0) (d : ℝ) (k M : ℕ)
    (hk : 1 ≤ k) (h : k ≤ M) :
    let V := (k:ℝ) * ∑ n ∈ Ico k M, (∑ i ∈ range (n+1), f i) / ((n:ℝ)*((n:ℝ)+1))
    let W := ∑ i ∈ range (M+1), f i * ((k:ℝ)/(max k i:ℕ) - (k:ℝ)/M)
    let P := fun n : ℕ => (∑ i ∈ range (n+1), f i*max ((n:ℝ)/i-1) 0) + (n:ℝ)*d
    V = W ∧ P k + V = ((k:ℝ)/M)*P M := by
  change prefixAverage f k M = weightedSum f k M ∧ _
  refine ⟨exchange f k M hk h,?_⟩
  change ramp f d k + prefixAverage f k M = _
  rw [exchange f k M hk h]
  exact boundary f hf d k M hk h
