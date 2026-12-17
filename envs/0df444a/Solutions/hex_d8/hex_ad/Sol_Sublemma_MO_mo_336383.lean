-- Prove2me | solution 1 for Sublemma.MO.mo_336383
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:55.061745+00:00
-- url     : https://prove2.me/submissions/d33ef70e-a6cb-4e99-852b-2c25d72d880d

import Mathlib
import Definitions.hex_9a.hex_52.Def_Sublemma_Rem_mo_336383

set_option autoImplicit false

open Problem

namespace OMA.P336383

open Problem

def GoodB (n : ℕ) (A : List ℕ) : Bool :=
  (List.range (n + 1)).all fun m =>
    decide (m < 1) || (List.range (A.length + 1)).any fun i =>
      (List.range (A.length + 1)).any fun j =>
        decide (i < j) && decide (((A.drop i).take (j - i)).sum = m)

lemma goodB_good {n : ℕ} {A : List ℕ} (h : GoodB n A = true) : Good n A := by
  intro m h1 h2
  unfold GoodB at h
  have := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    List.mem_range] at this
  rcases this with h0 | ⟨i, hi, j, hj, hij, hs⟩
  · omega
  · exact ⟨i, j, hij, by omega, hs⟩

lemma good_goodB {n : ℕ} {A : List ℕ} (h : Good n A) : GoodB n A = true := by
  unfold GoodB
  refine List.all_eq_true.mpr fun m hm => ?_
  have hm' := List.mem_range.mp hm
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    List.mem_range]
  by_cases h1 : m < 1
  · exact Or.inl h1
  · obtain ⟨i, j, hij, hj, hs⟩ := h m (by omega) (by omega)
    exact Or.inr ⟨i, by omega, j, by omega, hij, hs⟩

lemma cap {n : ℕ} {A : List ℕ} (h : Good n A) : Good n (A.map (min (n + 1))) := by
  intro m h1 h2
  obtain ⟨i, j, hij, hj, hs⟩ := h m h1 h2
  refine ⟨i, j, hij, by simpa using hj, ?_⟩
  rw [← List.map_drop, ← List.map_take]
  have : ((A.drop i).take (j - i)).map (min (n + 1)) = (A.drop i).take (j - i) := by
    conv_rhs => rw [← List.map_id ((A.drop i).take (j - i))]
    apply List.map_congr_left
    intro a ha
    have : a ≤ ((A.drop i).take (j - i)).sum := List.le_sum_of_mem ha
    simp only [id]
    omega
  rw [this]
  exact hs

end OMA.P336383

open OMA.P336383 Problem

lemma ub1 : ∀ a ∈ List.range 4, GoodB 2 [a + 1] = false := by decide +kernel
lemma ub2 : ∀ a ∈ List.range 6, ∀ b ∈ List.range 6, GoodB 4 [a + 1, b + 1] = false := by
  decide +kernel
lemma ub3 : ∀ a ∈ List.range 9, ∀ b ∈ List.range 9, ∀ c ∈ List.range 9,
    GoodB 7 [a + 1, b + 1, c + 1] = false := by decide +kernel
lemma ub4_0 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [0 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_1 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [1 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_2 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [2 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_3 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [3 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_4 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [4 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_5 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [5 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_6 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [6 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_7 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [7 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_8 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [8 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_9 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [9 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4_10 : ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [10 + 1, b + 1, c + 1, d + 1] = false := by decide +kernel
lemma ub4 : ∀ a ∈ List.range 11, ∀ b ∈ List.range 11, ∀ c ∈ List.range 11, ∀ d ∈ List.range 11,
    GoodB 10 [a + 1, b + 1, c + 1, d + 1] = false := by
  intro a ha
  have := List.mem_range.mp ha
  interval_cases a
  · exact ub4_0
  · exact ub4_1
  · exact ub4_2
  · exact ub4_3
  · exact ub4_4
  · exact ub4_5
  · exact ub4_6
  · exact ub4_7
  · exact ub4_8
  · exact ub4_9
  · exact ub4_10

lemma mono {n n' : ℕ} {A : List ℕ} (h : Good n A) (hn : n' ≤ n) : Good n' A :=
  fun m h1 h2 => h m h1 (h2.trans hn)

theorem solution :
    IsGreatest {n | Achievable 1 n} 1 ∧ IsGreatest {n | Achievable 2 n} 3 ∧
    IsGreatest {n | Achievable 3 n} 6 ∧ IsGreatest {n | Achievable 4 n} 9 := by
  refine ⟨⟨⟨[1], rfl, by simp, goodB_good (by decide +kernel)⟩, ?_⟩,
    ⟨⟨[1, 2], rfl, by simp, goodB_good (by decide +kernel)⟩, ?_⟩,
    ⟨⟨[1, 3, 2], rfl, by simp, goodB_good (by decide +kernel)⟩, ?_⟩,
    ⟨⟨[1, 1, 4, 3], rfl, by simp, goodB_good (by decide +kernel)⟩, ?_⟩⟩
  · rintro n ⟨A, hl, hp, hg⟩
    by_contra hlt
    have hg2 := cap (mono hg (show 2 ≤ n by omega))
    obtain ⟨a, rfl⟩ : ∃ a, A = [a] := by
      match A, hl with
      | [a], _ => exact ⟨a, rfl⟩
    have ha : 0 < a := hp a (by simp)
    have h1 := ub1 (min 3 a - 1) (List.mem_range.mpr (by omega))
    have ea : min 3 a - 1 + 1 = min 3 a := by omega
    rw [ea] at h1
    have h2 := good_goodB hg2
    simp only [List.map] at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · rintro n ⟨A, hl, hp, hg⟩
    by_contra hlt
    have hg2 := cap (mono hg (show 4 ≤ n by omega))
    obtain ⟨a, b, rfl⟩ : ∃ a b, A = [a, b] := by
      match A, hl with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have ha : 0 < a := hp a (by simp)
    have hb : 0 < b := hp b (by simp)
    have h1 := ub2 (min 5 a - 1) (List.mem_range.mpr (by omega)) (min 5 b - 1) (List.mem_range.mpr (by omega))
    have ea : min 5 a - 1 + 1 = min 5 a := by omega
    have eb : min 5 b - 1 + 1 = min 5 b := by omega
    rw [ea, eb] at h1
    have h2 := good_goodB hg2
    simp only [List.map] at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · rintro n ⟨A, hl, hp, hg⟩
    by_contra hlt
    have hg2 := cap (mono hg (show 7 ≤ n by omega))
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, A = [a, b, c] := by
      match A, hl with
      | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
    have ha : 0 < a := hp a (by simp)
    have hb : 0 < b := hp b (by simp)
    have hc : 0 < c := hp c (by simp)
    have h1 := ub3 (min 8 a - 1) (List.mem_range.mpr (by omega)) (min 8 b - 1) (List.mem_range.mpr (by omega)) (min 8 c - 1) (List.mem_range.mpr (by omega))
    have ea : min 8 a - 1 + 1 = min 8 a := by omega
    have eb : min 8 b - 1 + 1 = min 8 b := by omega
    have ec : min 8 c - 1 + 1 = min 8 c := by omega
    rw [ea, eb, ec] at h1
    have h2 := good_goodB hg2
    simp only [List.map] at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · rintro n ⟨A, hl, hp, hg⟩
    by_contra hlt
    have hg2 := cap (mono hg (show 10 ≤ n by omega))
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = [a, b, c, d] := by
      match A, hl with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    have ha : 0 < a := hp a (by simp)
    have hb : 0 < b := hp b (by simp)
    have hc : 0 < c := hp c (by simp)
    have hd : 0 < d := hp d (by simp)
    have h1 := ub4 (min 11 a - 1) (List.mem_range.mpr (by omega)) (min 11 b - 1) (List.mem_range.mpr (by omega)) (min 11 c - 1) (List.mem_range.mpr (by omega)) (min 11 d - 1) (List.mem_range.mpr (by omega))
    have ea : min 11 a - 1 + 1 = min 11 a := by omega
    have eb : min 11 b - 1 + 1 = min 11 b := by omega
    have ec : min 11 c - 1 + 1 = min 11 c := by omega
    have ed : min 11 d - 1 + 1 = min 11 d := by omega
    rw [ea, eb, ec, ed] at h1
    have h2 := good_goodB hg2
    simp only [List.map] at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
