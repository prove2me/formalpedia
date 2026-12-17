-- Prove2me | solution 1 for GeneralQPA.lemma_S5_29
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:26:16.305712+00:00
-- url     : https://prove2.me/submissions/cb3652d2-0359-46a1-8ae7-5079960a1732

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- The telescoping core of Lemma S5.29 for sequences indexed by `0, …, n`. -/
private lemma s529_aux (n : ℕ) (a b : ℕ → ℝ) (ha0 : 0 < a 0)
    (hmono : ∀ i, i < n → a i ≤ a (i + 1)) (hb : ∀ i, i ≤ n → 0 ≤ b i) (hb00 : b 0 ≤ a 0)
    (hbi : ∀ i, i < n → b (i + 1) ≤ a (i + 1) - a i) :
    (a 0 - b 0) / (a 0 + (∑ i ∈ Finset.range (n + 1), b i - b 0)) ≤
        ∏ i ∈ Finset.range (n + 1), (a i - b i) / a i ∧
      ∏ i ∈ Finset.range (n + 1), (a i - b i) / a i ≤
        (a n - ∑ i ∈ Finset.range (n + 1), b i) / a n ∧
      a 0 + (∑ i ∈ Finset.range (n + 1), b i - b 0) ≤ a n ∧
      b 0 ≤ ∑ i ∈ Finset.range (n + 1), b i ∧
      0 < a n := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, Finset.sum_singleton, sub_self,
      add_zero]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _, ha0⟩
  | succ n ih =>
    obtain ⟨hlo, hup, hX, hS0, han⟩ := ih (fun i hi => hmono i (by omega))
      (fun i hi => hb i (by omega)) (fun i hi => hbi i (by omega))
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range (n + 1), b i with hS
    set P := ∏ i ∈ Finset.range (n + 1), (a i - b i) / a i with hP
    have hbn := hbi n (by omega)
    have hmn := hmono n (by omega)
    have hbn0 := hb (n + 1) le_rfl
    have hb0 := hb 0 (by omega)
    have hSnn : 0 ≤ S := le_trans hb0 hS0
    have han1 : 0 < a (n + 1) := by linarith
    have hc : 0 ≤ (a (n + 1) - b (n + 1)) / a (n + 1) := div_nonneg (by linarith) han1.le
    have hX0 : 0 < a 0 + (S - b 0) := by linarith
    refine ⟨?_, ?_, ?_, ?_, han1⟩
    · calc (a 0 - b 0) / (a 0 + (S + b (n + 1) - b 0))
          ≤ (a 0 - b 0) / (a 0 + (S - b 0)) * ((a (n + 1) - b (n + 1)) / a (n + 1)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (by positivity)]
            have h1 : 0 ≤ a 0 - b 0 := by linarith
            have h2 : 0 ≤ a (n + 1) - b (n + 1) - (a 0 + (S - b 0)) := by linarith
            nlinarith [mul_nonneg (mul_nonneg h1 hbn0) h2]
        _ ≤ P * ((a (n + 1) - b (n + 1)) / a (n + 1)) := mul_le_mul_of_nonneg_right hlo hc
    · calc P * ((a (n + 1) - b (n + 1)) / a (n + 1))
          ≤ (a n - S) / a n * ((a (n + 1) - b (n + 1)) / a (n + 1)) :=
            mul_le_mul_of_nonneg_right hup hc
        _ ≤ (a (n + 1) - (S + b (n + 1))) / a (n + 1) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) han1]
            have h2 : 0 ≤ a (n + 1) - a n - b (n + 1) := by linarith
            nlinarith [mul_nonneg (mul_nonneg han1.le hSnn) h2]
    · linarith
    · linarith

/-- Lemma S5.29 (Bounds for almost-telescopic products), PDF 73. For `0 = A_0 < A_1 ≤ ⋯ ≤ A_d` and
`0 ≤ B_i ≤ A_i − A_{i−1}`:
`(A_1 − ΣB)/A_1 ≤ (A_1 − B_1)/(A_1 + Σ_{i≥2}B_i) ≤ Π_i (A_i − B_i)/A_i ≤ (A_d − ΣB)/A_d ≤ (A_d − B_1)/(A_d + Σ_{i≥2}B_i)`
(Eq. (S412)). (0-based: `A_1 = A 0`, `A_d = A (d−1)`.) -/
theorem solution {d : ℕ} (hd : 1 ≤ d) (A B : Fin d → ℝ) (hA0 : 0 < A ⟨0, by omega⟩)
    (hAmono : Monotone A)
    (hB : ∀ i : Fin d, 0 ≤ B i ∧ B i ≤ A i - (if h : 0 < i.val then A ⟨i.val - 1, by omega⟩ else 0)) :
    let A1 := A ⟨0, by omega⟩
    let Ad := A ⟨d - 1, by omega⟩
    let B1 := B ⟨0, by omega⟩
    let SB := ∑ i, B i
    (A1 - SB) / A1 ≤ (A1 - B1) / (A1 + (SB - B1)) ∧
      (A1 - B1) / (A1 + (SB - B1)) ≤ ∏ i, (A i - B i) / A i ∧
      ∏ i, (A i - B i) / A i ≤ (Ad - SB) / Ad ∧
      (Ad - SB) / Ad ≤ (Ad - B1) / (Ad + (SB - B1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  intro A1 Ad B1 SB
  let a : ℕ → ℝ := fun i => if h : i < n + 1 then A ⟨i, h⟩ else 0
  let b : ℕ → ℝ := fun i => if h : i < n + 1 then B ⟨i, h⟩ else 0
  have ha : ∀ i : Fin (n + 1), a i = A i := fun i => by
    show (if h : (i : ℕ) < n + 1 then A ⟨i, h⟩ else 0) = A i
    rw [dif_pos i.isLt]
  have hb' : ∀ i : Fin (n + 1), b i = B i := fun i => by
    show (if h : (i : ℕ) < n + 1 then B ⟨i, h⟩ else 0) = B i
    rw [dif_pos i.isLt]
  have hA1 : A1 = a 0 := by simp [A1, a]
  have hAd : Ad = a n := by
    simp only [Ad, a, dif_pos (Nat.lt_succ_self n)]
    congr 1
  have hB1 : B1 = b 0 := by simp [B1, b]
  have hSB : SB = ∑ i ∈ Finset.range (n + 1), b i := by
    simp only [SB]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => (hb' i).symm)
  have hprod : ∏ i, (A i - B i) / A i = ∏ i ∈ Finset.range (n + 1), (a i - b i) / a i := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => (a i - b i) / a i)]
    exact Finset.prod_congr rfl (fun i _ => by rw [ha, hb'])
  have hai : ∀ i (h : i < n + 1), a i = A ⟨i, h⟩ := fun i h => by
    show (if h : i < n + 1 then A ⟨i, h⟩ else 0) = A ⟨i, h⟩
    rw [dif_pos h]
  have hbi' : ∀ i (h : i < n + 1), b i = B ⟨i, h⟩ := fun i h => by
    show (if h : i < n + 1 then B ⟨i, h⟩ else 0) = B ⟨i, h⟩
    rw [dif_pos h]
  have key := s529_aux n a b (by rw [← hA1]; exact hA0)
    (fun i hi => by
      have := hAmono (show (⟨i, by omega⟩ : Fin (n + 1)) ≤ ⟨i + 1, by omega⟩ from
        Fin.mk_le_mk.mpr (by omega))
      rw [hai i (by omega), hai (i + 1) (by omega)]
      exact this)
    (fun i hi => by
      rw [hbi' i (by omega)]
      exact (hB ⟨i, by omega⟩).1)
    (by
      have := (hB ⟨0, by omega⟩).2
      rw [hai 0 (by omega), hbi' 0 (by omega)]
      simpa using this)
    (fun i hi => by
      have := (hB ⟨i + 1, by omega⟩).2
      rw [hai (i + 1) (by omega), hbi' (i + 1) (by omega), hai i (by omega)]
      simpa using this)
  obtain ⟨hlo, hup, hX, hS0, han⟩ := key
  rw [hprod, hA1, hAd, hB1, hSB]
  set S := ∑ i ∈ Finset.range (n + 1), b i
  have hT : 0 ≤ S - b 0 := by linarith
  have hb0 : 0 ≤ b 0 := by
    rw [hbi' 0 (by omega)]
    exact (hB ⟨0, by omega⟩).1
  have ha0 : 0 < a 0 := by rw [← hA1]; exact hA0
  refine ⟨?_, hlo, hup, ?_⟩
  · rw [div_le_div_iff₀ ha0 (by linarith)]
    nlinarith [mul_nonneg hb0 hT, sq_nonneg (S - b 0)]
  · rw [div_le_div_iff₀ han (by linarith)]
    nlinarith [mul_nonneg hb0 hT, sq_nonneg (S - b 0)]

