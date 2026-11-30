-- Prove2me | solution 2 for WeakGoldbach.symmetric_vonMangoldt_off_diagonal_lower_bound_triple_above_2e18
-- status  : ACCEPTED   (disprove)
-- author  : @OvermanOu
-- created : 2026-11-29T17:11:11.730618+00:00
-- url     : https://prove2.me/submissions/c37ed052-15d7-4052-a9b2-3a6d19e3f9b9

import Mathlib

open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace WeakGoldbach32MarginDisproof

/-! ### 1. Explicit logarithm bounds -/

lemma log_two_lt : Real.log 2 < (6932 / 10000 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6932 / 10000) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma log_three_lt : Real.log 3 < (10987 / 10000 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10987 / 10000) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma log_five_lt : Real.log 5 < (16095 / 10000 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16095 / 10000) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma log_seven_lt : Real.log 7 < (19460 / 10000 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19460 / 10000) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma log_ten_lt : Real.log 10 < (24 / 10 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 10) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)

lemma cheb2520_const_lt :
    (53 / 126 : ℝ) * Real.log 2 + (53 / 168 : ℝ) * Real.log 3 +
      (3 / 28 : ℝ) * Real.log 5 + (1 / 9 : ℝ) * Real.log 7 <
      (10269 / 10000 : ℝ) := by
  linarith [log_two_lt, log_three_lt, log_five_lt, log_seven_lt]

/-! ### 2. Chebyshev's `T(n)` and 2520-identity -/

noncomputable def Tsum (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ)

lemma Tsum_zero : Tsum 0 = 0 := by simp [Tsum]

lemma Tsum_one : Tsum 1 = 0 := by simp [Tsum]

lemma Tsum_succ (n : ℕ) : Tsum (n + 1) = Tsum n + Real.log ((n + 1 : ℕ) : ℝ) := by
  unfold Tsum
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp [Finset.mem_Icc])]
  ring

lemma Tsum_eq_sum_vonMangoldt (n : ℕ) :
    Tsum n = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * ((n / d : ℕ) : ℝ) := by
  unfold Tsum
  have hv : ∀ m ∈ Finset.Icc 1 n,
      Real.log (m : ℝ) = ∑ d ∈ Finset.Icc 1 n, if d ∣ m then (Λ d : ℝ) else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [← ArithmeticFunction.vonMangoldt_sum]
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, ne_eq]
      constructor
      · rintro ⟨⟨_, _⟩, hdm⟩
        exact ⟨hdm, by omega⟩
      · rintro ⟨hdm, hm0⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
        have hd_le : d ≤ n := (Nat.le_of_dvd (by omega) hdm).trans hm.2
        exact ⟨⟨hd_pos, hd_le⟩, hdm⟩
    · intro d _; rfl
  rw [Finset.sum_congr rfl hv, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
    have hset : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
        (Finset.Icc 1 (n / d)).image (fun k => d * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hd.1).2 (by simpa [mul_comm] using hmn)
      · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
        have hdm : d * k ≤ n := by
          calc
            d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hkd
            _ ≤ n := Nat.mul_div_le n d
        exact ⟨⟨Nat.mul_pos hd.1 hk1, hdm⟩, ⟨k, rfl⟩⟩
    rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))]
    simp
  rw [hcard, mul_comm]

def cheb2520Terms : List (ℕ × ℤ) :=
  [(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (12, -1),
   (15, 1), (18, -1), (28, 1), (30, -2), (36, 1), (40, -1), (45, -1), (60, 1),
   (90, 2), (105, -1), (120, 1), (140, 1), (168, -1), (180, -2), (210, 2),
   (252, -1), (315, 1), (420, -1), (504, 1), (630, -1), (840, -1), (1260, -1),
   (2520, -1)]

def w2520Z (q : ℕ) : ℤ :=
  (cheb2520Terms.map (fun p => p.2 * ((q / p.1 : ℕ) : ℤ))).sum

private lemma cheb2520_dvd_all :
    cheb2520Terms.all (fun p => decide (1 ≤ p.1 ∧ p.1 ∣ 2520)) = true := by decide

private lemma cheb2520_sum_2520 :
    (cheb2520Terms.map (fun p => p.2 * ((2520 / p.1 : ℕ) : ℤ))).sum = 0 := by decide

private lemma cheb2520_mod_nonneg :
    (List.range 60).all
      (fun i => (List.range 42).all (fun j => decide (0 ≤ w2520Z (42 * i + j)))) = true := by
  decide +kernel

private lemma cheb2520_small_ge1 :
    (List.range 36).all (fun r => decide (r = 0 ∨ 1 ≤ w2520Z r)) = true := by decide

private lemma w2520Z_periodic (k r : ℕ) :
    w2520Z (2520 * k + r) = w2520Z r := by
  have hmap : ∀ (l : List (ℕ × ℤ)),
      l.all (fun p => decide (1 ≤ p.1 ∧ p.1 ∣ 2520)) = true →
      (l.map (fun p => p.2 * (((2520 * k + r) / p.1 : ℕ) : ℤ))).sum =
        (l.map (fun p => p.2 * ((2520 / p.1 : ℕ) : ℤ))).sum * (k : ℤ) +
        (l.map (fun p => p.2 * ((r / p.1 : ℕ) : ℤ))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
      rcases hl with ⟨⟨hd1, m, hm⟩, htl⟩
      have h2520 : 2520 / hd.1 = m := by rw [hm, Nat.mul_div_cancel_left _ hd1]
      have hdiv : (2520 * k + r) / hd.1 = m * k + r / hd.1 := by
        rw [show 2520 * k + r = r + hd.1 * (m * k) by rw [hm]; ring]
        rw [Nat.add_mul_div_left _ _ hd1]
        omega
      simp only [List.map_cons, List.sum_cons]
      have hterm : hd.2 * (((2520 * k + r) / hd.1 : ℕ) : ℤ) =
          hd.2 * ((2520 / hd.1 : ℕ) : ℤ) * (k : ℤ) + hd.2 * ((r / hd.1 : ℕ) : ℤ) := by
        rw [h2520, hdiv, Nat.cast_add, Nat.cast_mul]
        ring
      have ihtl := ih htl
      linarith
  have h := hmap cheb2520Terms cheb2520_dvd_all
  change w2520Z (2520 * k + r) =
      (cheb2520Terms.map (fun p => p.2 * ((2520 / p.1 : ℕ) : ℤ))).sum * (k : ℤ) + w2520Z r at h
  rw [cheb2520_sum_2520] at h
  linarith

lemma w2520Z_nonneg (q : ℕ) : 0 ≤ w2520Z q := by
  have hq : q = 2520 * (q / 2520) + q % 2520 := (Nat.div_add_mod q 2520).symm
  have hr : q % 2520 < 2520 := Nat.mod_lt q (by omega)
  rw [hq, w2520Z_periodic]
  let r := q % 2520
  let i := r / 42
  let j := r % 42
  have hi : i < 60 := by dsimp [i, r]; omega
  have hj : j < 42 := by dsimp [j]; exact Nat.mod_lt _ (by omega)
  have hr_eq : r = 42 * i + j := (Nat.div_add_mod r 42).symm
  have h1 := (List.all_eq_true.1 cheb2520_mod_nonneg) i (List.mem_range.2 hi)
  have h2 := (List.all_eq_true.1 h1) j (List.mem_range.2 hj)
  change 0 ≤ w2520Z r
  rw [hr_eq]
  exact of_decide_eq_true h2

lemma w2520Z_small (q : ℕ) (hq1 : 1 ≤ q) (hq35 : q ≤ 35) : 1 ≤ w2520Z q := by
  have h := (List.all_eq_true.1 cheb2520_small_ge1) q (List.mem_range.2 (by omega))
  rcases of_decide_eq_true h with rfl | h1
  · omega
  · exact h1

lemma psi_eq_sum_Icc_one (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  rw [show Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp [Finset.mem_Icc])]
  simp

noncomputable def U2520 (n : ℕ) : ℝ :=
  (cheb2520Terms.map (fun p => (p.2 : ℝ) * Tsum (n / p.1))).sum

private lemma list_sum_map_finset {α : Type*} (l : List α) (s : Finset ℕ) (f : α → ℕ → ℝ) :
    (l.map (fun a => ∑ d ∈ s, f a d)).sum = ∑ d ∈ s, (l.map (fun a => f a d)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma psi_sub_psi_div36_le (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 36 : ℕ) : ℝ) ≤ U2520 n := by
  rw [psi_eq_sum_Icc_one n, psi_eq_sum_Icc_one (n / 36)]
  have hsub : (∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ)) - ∑ d ∈ Finset.Icc 1 (n / 36), (Λ d : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, if n / 36 < d then (Λ d : ℝ) else 0 := by
    have hsplit : ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) =
        (∑ d ∈ Finset.Icc 1 n, if d ≤ n / 36 then (Λ d : ℝ) else 0) +
        (∑ d ∈ Finset.Icc 1 n, if n / 36 < d then (Λ d : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ≤ n / 36 <;> simp [hd, not_lt.mpr]
    have hlow : (∑ d ∈ Finset.Icc 1 n, if d ≤ n / 36 then (Λ d : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 (n / 36), (Λ d : ℝ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext d
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle : n / 36 ≤ n := Nat.div_le_self n 36
        omega
      · intro d _; rfl
    linarith
  rw [hsub]
  have hTdiv : ∀ k : ℕ, 1 ≤ k →
      Tsum (n / k) = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (((n / d) / k : ℕ) : ℝ) := by
    intro k hk
    rw [Tsum_eq_sum_vonMangoldt (n / k)]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self n k))]
    · apply Finset.sum_congr rfl
      intro d _
      rw [Nat.div_div_eq_div_mul, mul_comm k d, ← Nat.div_div_eq_div_mul]
    · intro d hd hdnot
      simp only [Finset.mem_Icc, not_and, not_le] at hd hdnot
      have hzero : (n / d) / k = 0 := by
        rw [Nat.div_div_eq_div_mul, mul_comm d k, ← Nat.div_div_eq_div_mul]
        exact Nat.div_eq_of_lt (hdnot hd.1)
      rw [hzero]
      simp
  have hU_eq : U2520 n = ∑ d ∈ Finset.Icc 1 n, (Λ d : ℝ) * (w2520Z (n / d) : ℝ) := by
    unfold U2520
    have hmap : cheb2520Terms.map (fun p => (p.2 : ℝ) * Tsum (n / p.1)) =
        cheb2520Terms.map (fun p => ∑ d ∈ Finset.Icc 1 n,
          (Λ d : ℝ) * ((p.2 : ℝ) * (((n / d) / p.1 : ℕ) : ℝ))) := by
      refine List.map_congr_left ?_
      intro p hp
      have hp1 : 1 ≤ p.1 := (of_decide_eq_true ((List.all_eq_true.1 cheb2520_dvd_all) p hp)).1
      rw [hTdiv p.1 hp1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hmap, list_sum_map_finset]
    apply Finset.sum_congr rfl
    intro d _
    have hl : ∀ (l : List (ℕ × ℤ)),
        (l.map (fun a => (Λ d : ℝ) * ((a.2 : ℝ) * (((n / d) / a.1 : ℕ) : ℝ)))).sum =
        (Λ d : ℝ) * ((l.map (fun a => a.2 * (((n / d) / a.1 : ℕ) : ℤ))).sum : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast] at ih ⊢
        linarith
    exact hl cheb2520Terms
  rw [hU_eq]
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_Icc] at hd
  have hΛ : 0 ≤ (Λ d : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hgt : n / 36 < d
  · rw [if_pos hgt]
    have hq1 : 1 ≤ n / d := Nat.div_pos hd.2 hd.1
    have hq35 : n / d ≤ 35 := by
      have hmul : n < 36 * d := by
        by_contra hle
        push Not at hle
        have : 36 ≤ n / d := (Nat.le_div_iff_mul_le hd.1).2 (by linarith)
        have : d ≤ n / 36 := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
        omega
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd.1).2 (by omega))
    have hw1 : (1 : ℝ) ≤ (w2520Z (n / d) : ℝ) := by exact_mod_cast w2520Z_small _ hq1 hq35
    nlinarith
  · rw [if_neg hgt]
    have hw : (0 : ℝ) ≤ (w2520Z (n / d) : ℝ) := by exact_mod_cast w2520Z_nonneg (n / d)
    exact mul_nonneg hΛ hw

/-! ### 3. Elementary Stirling bounds for `Tsum` and `U2520` -/

lemma log_succ_div_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hn_pos)
  have hm := mul_le_mul_of_nonneg_left h hn_pos.le
  have hsimp : (n : ℝ) * ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) = 1 := by
    push_cast; field_simp; ring
  linarith

lemma one_le_succ_mul_log_succ_div (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have harg : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos harg
  have hm := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  have hsimp : ((n + 1 : ℕ) : ℝ) * (1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹) = 1 := by
    push_cast; field_simp; ring
  linarith

lemma Tsum_lower (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Tsum n := by
  induction n with
  | zero => simp [Tsum_zero]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Tsum_one]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      rw [Tsum_succ]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
        Real.log_div hn1_pos.ne' hn_pos.ne'
      have hstep := log_succ_div_le n hn
      rw [hlog] at hstep
      have hid : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) =
          ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) + Real.log ((n + 1 : ℕ) : ℝ) +
            ((n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) - 1) := by
        push_cast; ring
      linarith

lemma Tsum_upper (n : ℕ) (hn : 1 ≤ n) :
    Tsum n ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [Tsum_one]
  | succ k hk ih =>
    rw [Tsum_succ]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
      Real.log_div hk1_pos.ne' hk_pos.ne'
    have hstep := one_le_succ_mul_log_succ_div k hk
    rw [hlog] at hstep
    have hid : (((k + 1 : ℕ) : ℝ) + 1) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 =
        (((k : ℝ) + 1) * Real.log (k : ℝ) - (k : ℝ) + 1) + Real.log ((k + 1 : ℕ) : ℝ) +
          (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) - 1) := by
      push_cast; ring
    linarith

lemma log_mul_sub_diff_le (x a : ℝ) (ha : 1 ≤ a) (hax : a ≤ x) :
    (x * Real.log x - x) - (a * Real.log a - a) ≤ (x - a) * Real.log x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx_pos ha_pos)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h ha_pos.le
  have hsimp : a * (x / a - 1) = x - a := by field_simp
  linarith

lemma x_log_sub_mono {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    a * Real.log a - a ≤ x * Real.log x - x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx_pos ha_pos)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx_pos.le
  have hsimp : x * (1 - (x / a)⁻¹) = x - a := by field_simp
  have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg ha
  have hax_log : (a - x) * Real.log a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_nn
  linarith

lemma neg_Tsum_div_le (n d : ℕ) (hd : 1 ≤ d) (hnd : d ≤ n) :
    -Tsum (n / d) ≤ -((n : ℝ) / (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ)) +
      Real.log (n : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := Nat.lt_of_lt_of_le (by omega : 0 < d) hnd
    exact_mod_cast this
  have ha1 : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hnd hd
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by exact_mod_cast Nat.cast_div_le
  have hsub1 : (n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ) ≤ 1 := by
    have hnat : n < (n / d + 1) * d := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (Nat.succ_le_iff.mp hd)
    have hlt : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hnat
    have hdiv : (n : ℝ) / (d : ℝ) < ((n / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).2 hlt
    linarith
  have hdiff := log_mul_sub_diff_le ((n : ℝ) / d) ((n / d : ℕ) : ℝ) ha1 hle
  have hlogx : Real.log ((n : ℝ) / d) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (div_pos hn_pos hd_pos) (div_le_self hn_pos.le (by exact_mod_cast hd))
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / d) := Real.log_nonneg (ha1.trans hle)
  have hmul : ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) * Real.log ((n : ℝ) / d) ≤ Real.log (n : ℝ) := by
    calc
      ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) * Real.log ((n : ℝ) / d)
          ≤ 1 * Real.log ((n : ℝ) / d) := mul_le_mul_of_nonneg_right hsub1 hlog_nn
      _ ≤ Real.log (n : ℝ) := by linarith
  linarith [Tsum_lower (n / d)]

lemma Tsum_div_le (n d : ℕ) (hd : 1 ≤ d) (hnd : d ≤ n) :
    Tsum (n / d) ≤ (n : ℝ) / (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ) +
      Real.log (n : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have ha1 : (1 : ℕ) ≤ n / d := Nat.div_pos hnd hd
  have ha_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by positivity
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by exact_mod_cast Nat.cast_div_le
  have hmono := x_log_sub_mono (by exact_mod_cast ha1) hle
  have hlog_le : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log ha_pos (hle.trans (div_le_self (by positivity) (by exact_mod_cast hd)))
  have hT := Tsum_upper (n / d) ha1
  linarith

private lemma term_upper_bound (n d : ℕ) (c : ℤ) (hd : 1 ≤ d) (hnd : d ≤ n) :
    (c : ℝ) * Tsum (n / d) ≤
      (c : ℝ) * ((n : ℝ) / (d : ℝ) * (Real.log (n : ℝ) - Real.log (d : ℝ)) - (n : ℝ) / (d : ℝ)) +
        ((Int.natAbs c : ℕ) : ℝ) * (Real.log (n : ℝ) + 1) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := Nat.lt_of_lt_of_le hd hnd
    exact_mod_cast this
  have hdiv : Real.log ((n : ℝ) / (d : ℝ)) = Real.log (n : ℝ) - Real.log (d : ℝ) :=
    Real.log_div hn_pos.ne' hd_pos.ne'
  rcases le_or_gt 0 c with hc | hc
  · have hpos := Tsum_div_le n d hd hnd
    rw [hdiv] at hpos
    have hc_real : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hmul := mul_le_mul_of_nonneg_left hpos hc_real
    have hk_nat : (Int.natAbs c : ℤ) = c := Int.natAbs_of_nonneg hc
    have habs : ((Int.natAbs c : ℕ) : ℝ) = (c : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), hk_nat]
    rw [habs]
    linarith
  · have hneg := neg_Tsum_div_le n d hd hnd
    rw [hdiv] at hneg
    have hk_nat : (Int.natAbs c : ℤ) = -c := Int.ofNat_natAbs_of_nonpos hc.le
    have hk_real : ((Int.natAbs c : ℕ) : ℝ) = -(c : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), hk_nat, Int.cast_neg]
    have hk_nn : (0 : ℝ) ≤ ((Int.natAbs c : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hneg hk_nn
    rw [hk_real] at hmul ⊢
    linarith

private lemma cheb2520_in_range :
    cheb2520Terms.all (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ 2520)) = true := by decide

private lemma cheb2520_abs_sum :
    (cheb2520Terms.map (fun p => Int.natAbs p.2)).sum = 35 := by decide

private lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma cheb2520_error_bound (n : ℕ) (hn : 2520 ≤ n) :
    U2520 n ≤ (10269 / 10000 : ℝ) * (n : ℝ) + 35 * Real.log (n : ℝ) + 35 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsum_ub : U2520 n ≤
      (cheb2520Terms.map (fun p =>
        (p.2 : ℝ) * ((n : ℝ) / (p.1 : ℝ) * (Real.log (n : ℝ) - Real.log (p.1 : ℝ)) -
          (n : ℝ) / (p.1 : ℝ)) +
        ((Int.natAbs p.2 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1))).sum := by
    unfold U2520
    apply list_map_sum_le
    intro p hp
    have hp_rng := of_decide_eq_true ((List.all_eq_true.1 cheb2520_in_range) p hp)
    exact term_upper_bound n p.1 p.2 hp_rng.1 (hp_rng.2.trans hn)
  have hcoef0 : (cheb2520Terms.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum = 0 := by
    have hcast_sum : ∀ (l : List (ℕ × ℤ)),
        (l.map (fun p => (p.2 : ℝ) * ((2520 / p.1 : ℕ) : ℝ))).sum =
        ((l.map (fun p => p.2 * ((2520 / p.1 : ℕ) : ℤ))).sum : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast] at ih ⊢
        linarith
    have h2520 : (cheb2520Terms.map (fun p => (p.2 : ℝ) * ((2520 / p.1 : ℕ) : ℝ))).sum = 0 := by
      rw [hcast_sum cheb2520Terms, cheb2520_sum_2520]; simp
    have heq : cheb2520Terms.map (fun p => (p.2 : ℝ) * ((2520 / p.1 : ℕ) : ℝ)) =
        cheb2520Terms.map (fun p => (2520 : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) := by
      refine List.map_congr_left ?_
      intro p hp
      have hp_dvd := of_decide_eq_true ((List.all_eq_true.1 cheb2520_dvd_all) p hp)
      have hnat : ((2520 / p.1 : ℕ) : ℝ) = (2520 : ℝ) / (p.1 : ℝ) := by
        rcases hp_dvd.2 with ⟨m, hm⟩
        have hm1 : 2520 / p.1 = m := by rw [hm, Nat.mul_div_cancel_left _ hp_dvd.1]
        have hp_pos : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
        rw [hm1]
        have hm_real : (2520 : ℝ) = (p.1 : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [hm_real, mul_div_cancel_left₀ _ hp_pos]
      rw [hnat]
      ring
    rw [heq] at h2520
    have hfac : ∀ l : List (ℕ × ℤ),
        (l.map (fun p => (2520 : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ)))).sum =
          (2520 : ℝ) * (l.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hfac] at h2520
    linarith
  have hlog_main :
      -(cheb2520Terms.map (fun p => ((p.2 : ℝ) / (p.1 : ℝ)) * Real.log (p.1 : ℝ))).sum =
        (53 / 126 : ℝ) * Real.log 2 + (53 / 168 : ℝ) * Real.log 3 +
          (3 / 28 : ℝ) * Real.log 5 + (1 / 9 : ℝ) * Real.log 7 := by
    dsimp [cheb2520Terms]
    have hl1 : Real.log (1 : ℝ) = 0 := Real.log_one
    have hl6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hl10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hl12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
      rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hl18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
      rw [show (18 : ℝ) = 2 * (3 : ℝ) ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl28 : Real.log (28 : ℝ) = 2 * Real.log 2 + Real.log 7 := by
      rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    have hl36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 := by
      rw [show (36 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have hl40 : Real.log (40 : ℝ) = 3 * Real.log 2 + Real.log 5 := by
      rw [show (40 : ℝ) = (2 : ℝ) ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl45 : Real.log (45 : ℝ) = 2 * Real.log 3 + Real.log 5 := by
      rw [show (45 : ℝ) = (3 : ℝ) ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl60 : Real.log (60 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl90 : Real.log (90 : ℝ) = Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (90 : ℝ) = 2 * (3 : ℝ) ^ 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl105 : Real.log (105 : ℝ) = Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    have hl120 : Real.log (120 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (120 : ℝ) = (2 : ℝ) ^ 3 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl140 : Real.log (140 : ℝ) = 2 * Real.log 2 + Real.log 5 + Real.log 7 := by
      rw [show (140 : ℝ) = (2 : ℝ) ^ 2 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl168 : Real.log (168 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
      rw [show (168 : ℝ) = (2 : ℝ) ^ 3 * 3 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl180 : Real.log (180 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (180 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    have hl210 : Real.log (210 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    have hl252 : Real.log (252 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by
      rw [show (252 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    have hl315 : Real.log (315 : ℝ) = 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (315 : ℝ) = (3 : ℝ) ^ 2 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl420 : Real.log (420 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (420 : ℝ) = (2 : ℝ) ^ 2 * 3 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have hl504 : Real.log (504 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by
      rw [show (504 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 2 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    have hl630 : Real.log (630 : ℝ) = Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (630 : ℝ) = 2 * (3 : ℝ) ^ 2 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have hl840 : Real.log (840 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (840 : ℝ) = (2 : ℝ) ^ 3 * 3 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have hl1260 : Real.log (1260 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (1260 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have hl2520 : Real.log (2520 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (2520 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 2 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    rw [hl6, hl10, hl12, hl15, hl18, hl28, hl30, hl36, hl40, hl45, hl60, hl90,
      hl105, hl120, hl140, hl168, hl180, hl210, hl252, hl315, hl420, hl504, hl630,
      hl840, hl1260, hl2520]
    ring
  have hsplit_sum :
      (cheb2520Terms.map (fun p =>
        (p.2 : ℝ) * ((n : ℝ) / (p.1 : ℝ) * (Real.log (n : ℝ) - Real.log (p.1 : ℝ)) -
          (n : ℝ) / (p.1 : ℝ)) +
        ((Int.natAbs p.2 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1))).sum =
      ((n : ℝ) * (Real.log (n : ℝ) - 1)) * (cheb2520Terms.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum -
      (n : ℝ) * (cheb2520Terms.map (fun p => ((p.2 : ℝ) / (p.1 : ℝ)) * Real.log (p.1 : ℝ))).sum +
      ((cheb2520Terms.map (fun p => Int.natAbs p.2)).sum : ℝ) * (Real.log (n : ℝ) + 1) := by
    have hel : ∀ l : List (ℕ × ℤ),
        (l.map (fun p =>
          (p.2 : ℝ) * ((n : ℝ) / (p.1 : ℝ) * (Real.log (n : ℝ) - Real.log (p.1 : ℝ)) -
            (n : ℝ) / (p.1 : ℝ)) +
          ((Int.natAbs p.2 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1))).sum =
        ((n : ℝ) * (Real.log (n : ℝ) - 1)) * (l.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum -
        (n : ℝ) * (l.map (fun p => ((p.2 : ℝ) / (p.1 : ℝ)) * Real.log (p.1 : ℝ))).sum +
        ((l.map (fun p => Int.natAbs p.2)).sum : ℝ) * (Real.log (n : ℝ) + 1) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
        rw [ih]
        ring
    exact hel cheb2520Terms
  have hU_le := hsum_ub.trans_eq hsplit_sum
  rw [hcoef0, mul_zero, zero_sub, neg_mul_eq_mul_neg, hlog_main, cheb2520_abs_sum] at hU_le
  have hmc := mul_le_mul_of_nonneg_left cheb2520_const_lt.le hn_pos.le
  norm_num at hmc hU_le
  linarith

/-! ### 4. Linear upper bound `psi n ≤ 1.0565 * n + 2 * 10^9` -/

lemma psi_le_linear (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ (10565 / 10000 : ℝ) * (n : ℝ) + (2 * 10 ^ 9 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 10 ^ 8
    · have hmath := Chebyshev.psi_le_const_mul_self (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have hlog4 : Real.log 4 < 2 := by
        have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
        exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)
      have hn_le : (n : ℝ) ≤ 10 ^ 8 := by exact_mod_cast hn
      have h1 : Chebyshev.psi (n : ℝ) ≤ 6 * (n : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have h2 : (6 : ℝ) * (n : ℝ) ≤ (2 * 10 ^ 9 : ℝ) := by linarith
      linarith [show (0 : ℝ) ≤ (10565 / 10000 : ℝ) * (n : ℝ) by positivity]
    · have hn_gt : 10 ^ 8 < n := lt_of_not_ge hn
      have hdiv_lt : n / 36 < n := Nat.div_lt_self (by omega) (by omega)
      have ih36 := ih (n / 36) hdiv_lt
      have hstep := psi_sub_psi_div36_le n
      have herr := cheb2520_error_bound n (by omega)
      have hlog_bound : Real.log (n : ℝ) ≤ (n : ℝ) / (1000000 : ℝ) + 15 := by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hdiv : Real.log ((n : ℝ) / (1000000 : ℝ)) ≤ (n : ℝ) / (1000000 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h106lt : Real.log (1000000 : ℝ) < 15 := by
          rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]
          norm_num
          linarith [log_ten_lt]
        have hadd : Real.log (n : ℝ) = Real.log ((n : ℝ) / (1000000 : ℝ)) + Real.log (1000000 : ℝ) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp
        linarith
      have herr2 : 35 * Real.log (n : ℝ) + 35 ≤ (2 / 10000 : ℝ) * (n : ℝ) := by
        have : (100000000 : ℝ) < n := by exact_mod_cast hn_gt
        linarith
      have hdiv36 : ((n / 36 : ℕ) : ℝ) ≤ (n : ℝ) / 36 := by exact_mod_cast Nat.cast_div_le
      linarith

/-! ### 5. Double sum and diagonal upper bounds -/

lemma sum_psi_Icc_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, Chebyshev.psi (k : ℝ) ≤
      (10565 / 10000 : ℝ) * ((M : ℝ) * ((M : ℝ) + 1) / 2) + (2 * 10 ^ 9 : ℝ) * (M : ℝ) := by
  have h1 : ∑ k ∈ Finset.Icc 1 M, Chebyshev.psi (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 M, ((10565 / 10000 : ℝ) * (k : ℝ) + (2 * 10 ^ 9 : ℝ)) :=
    Finset.sum_le_sum (fun k _ => psi_le_linear k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc] at h1
  have hsumk : (∑ k ∈ Finset.Icc 1 M, (k : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
    have hnat : (∑ k ∈ Finset.Icc 1 M, k) * 2 = M * (M + 1) := by
      have h0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp [Finset.mem_range, Finset.mem_Icc]; omega
      have hrange : ∑ k ∈ Finset.Icc 1 M, k = ∑ k ∈ Finset.range (M + 1), k := by
        rw [h0, Finset.sum_insert (by simp), zero_add]
      rw [hrange, Finset.sum_range_id_mul_two]
      simp [mul_comm]
    have hreal : (∑ k ∈ Finset.Icc 1 M, (k : ℝ)) * 2 = (M : ℝ) * ((M : ℝ) + 1) := by
      have hcast : ((∑ k ∈ Finset.Icc 1 M, k : ℕ) : ℝ) * 2 = ((M * (M + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    linarith
  rw [hsumk] at h1
  simp only [nsmul_eq_mul] at h1
  have hcard : (((M + 1 - 1 : ℕ) : ℝ)) = (M : ℝ) := by simp
  rw [hcard] at h1
  linarith

lemma double_vonMangoldt_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (2 * m - 1),
      (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      2 * (10565 / 10000 : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      4 * (10565 / 10000 : ℝ) * (2 * 10 ^ 9 : ℝ) * (N : ℝ) +
      (2 * 10 ^ 9 : ℝ) ^ 2 := by
  have hstep1 :
      (∑ m ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (2 * m - 1),
        (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ) *
        ∑ b ∈ Finset.Icc 1 (2 * N - a), (Λ b : ℝ) := by
    have hlhs :
        (∑ m ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (2 * m - 1),
          (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) =
        ∑ a ∈ Finset.Icc 1 (2 * N - 1), ∑ m ∈ Finset.Icc 1 N,
          if a ≤ 2 * m - 1 then (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) else 0 := by
      have h1 : ∀ m ∈ Finset.Icc 1 N,
          (∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) =
          ∑ a ∈ Finset.Icc 1 (2 * N - 1),
            if a ≤ 2 * m - 1 then (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) else 0 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hlhs]
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [← Finset.sum_filter, Finset.mul_sum]
    let s := (Finset.Icc 1 N).filter (fun m => a ≤ 2 * m - 1)
    have himg : ∑ m ∈ s, (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) =
        ∑ b ∈ s.image (fun m => 2 * m - a), (Λ a : ℝ) * (Λ b : ℝ) := by
      symm
      apply Finset.sum_image
      intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
      omega
    rw [himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      rcases hb with ⟨m, hm, rfl⟩
      omega
    · intro b _ _
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hstep2 :
      (∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ) *
        ∑ b ∈ Finset.Icc 1 (2 * N - a), (Λ b : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 (2 * N - 1),
        (Λ a : ℝ) * ((10565 / 10000 : ℝ) * ((2 * N - a : ℕ) : ℝ) + (2 * 10 ^ 9 : ℝ)) := by
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    rw [← psi_eq_sum_Icc_one (2 * N - a)]
    exact psi_le_linear (2 * N - a)
  have hstep3 :
      (∑ a ∈ Finset.Icc 1 (2 * N - 1),
        (Λ a : ℝ) * ((10565 / 10000 : ℝ) * ((2 * N - a : ℕ) : ℝ) + (2 * 10 ^ 9 : ℝ))) =
      (10565 / 10000 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * N - 1), Chebyshev.psi (k : ℝ) +
      (2 * 10 ^ 9 : ℝ) * Chebyshev.psi ((2 * N - 1 : ℕ) : ℝ) := by
    have hsplit : (∑ a ∈ Finset.Icc 1 (2 * N - 1),
        (Λ a : ℝ) * ((10565 / 10000 : ℝ) * ((2 * N - a : ℕ) : ℝ) + (2 * 10 ^ 9 : ℝ))) =
        (10565 / 10000 : ℝ) * (∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ) * ((2 * N - a : ℕ) : ℝ)) +
        (2 * 10 ^ 9 : ℝ) * (∑ a ∈ Finset.Icc 1 (2 * N - 1), (Λ a : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [hsplit, ← psi_eq_sum_Icc_one (2 * N - 1)]
    congr 2
    have hk : ∑ k ∈ Finset.Icc 1 (2 * N - 1), Chebyshev.psi (k : ℝ) =
        ∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 k, (Λ a : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _; exact psi_eq_sum_Icc_one k
    rw [hk]
    have hswap : (∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 k, (Λ a : ℝ)) =
        ∑ a ∈ Finset.Icc 1 (2 * N - 1), ∑ k ∈ Finset.Icc a (2 * N - 1), (Λ a : ℝ) := by
      have h1 : (∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 k, (Λ a : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (2 * N - 1), ∑ a ∈ Finset.Icc 1 (2 * N - 1),
            if a ≤ k then (Λ a : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_Icc] at ha
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro _ _; rfl
    rw [hswap]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    congr 1
    have : (2 * N - 1 + 1 - a : ℕ) = 2 * N - a := by omega
    rw [this]
  have hsumpsi := sum_psi_Icc_le (2 * N - 1)
  have hpsi2N := psi_le_linear (2 * N - 1)
  have hMle : ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * N) 1
  have htri : ((2 * N - 1 : ℕ) : ℝ) * (((2 * N - 1 : ℕ) : ℝ) + 1) / 2 ≤ 2 * (N : ℝ) ^ 2 := by
    have : ((2 * N - 1 : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have h1 : 2 * N - 1 + 1 = 2 * N := by omega
      exact_mod_cast h1.le
    nlinarith [show (0 : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) by positivity]
  have hbound :
      (10565 / 10000 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * N - 1), Chebyshev.psi (k : ℝ) +
      (2 * 10 ^ 9 : ℝ) * Chebyshev.psi ((2 * N - 1 : ℕ) : ℝ) ≤
      2 * (10565 / 10000 : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      4 * (10565 / 10000 : ℝ) * (2 * 10 ^ 9 : ℝ) * (N : ℝ) +
      (2 * 10 ^ 9 : ℝ) ^ 2 := by
    nlinarith
  exact hstep1.trans (hstep2.trans (hstep3.trans_le hbound))

lemma diag_vonMangoldt_sq_sum_le (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (Λ m : ℝ) ^ 2) ≤
      Real.log (max (N : ℝ) 1) * ((10565 / 10000 : ℝ) * (N : ℝ) + (2 * 10 ^ 9 : ℝ)) := by
  have h1 : ∑ m ∈ Finset.Icc 1 N, (Λ m : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 N, Real.log (max (N : ℝ) 1) * (Λ m : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog : (Λ m : ℝ) ≤ Real.log (max (N : ℝ) 1) := by
      calc
        (Λ m : ℝ) ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (max (N : ℝ) 1) :=
          Real.log_le_log hm_pos (le_trans (by exact_mod_cast hm.2) (le_max_left _ _))
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := m)
    nlinarith
  rw [← Finset.mul_sum, ← psi_eq_sum_Icc_one N] at h1
  have hlog_nn : 0 ≤ Real.log (max (N : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
  exact h1.trans (mul_le_mul_of_nonneg_left (psi_le_linear N) hlog_nn)

/-! ### 6. Algebraic block average of `S(m)` over odd primes up to 29 -/

noncomputable def fP (P : List ℕ) (m : ℕ) : ℝ :=
  (P.map (fun p => if p ∣ m then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)).prod

noncomputable def blockMean (P : List ℕ) : ℝ :=
  (P.map (fun p => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))).prod

lemma fP_nonneg (P : List ℕ) (hP : ∀ p ∈ P, 3 ≤ p) (m : ℕ) : 0 ≤ fP P m := by
  induction P with
  | nil => simp [fP]
  | cons p Ps ih =>
    simp only [fP, List.map_cons, List.prod_cons]
    have hp3 : 3 ≤ p := hP p (by simp)
    have hfac : 0 ≤ (if p ∣ m then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      split_ifs
      · have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        exact div_nonneg (by linarith) (by linarith)
      · norm_num
    exact mul_nonneg hfac (ih (fun q hq => hP q (by simp [hq])))

private lemma single_residue_sum (p D a : ℕ) (hp : 3 ≤ p) (hcop : Nat.Coprime p D) :
    ∑ q ∈ Finset.range p, (if p ∣ a + D * q then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
      (p : ℝ) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
  let g : ℕ → ℕ := fun q => (a + D * q) % p
  have hinj : Set.InjOn g (Finset.range p) := by
    intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hq1 hq2
    dsimp only [g] at heq
    rcases le_total q1 q2 with h12 | h21
    · have hsub : p ∣ D * (q2 - q1) := by
        have hm1 : (a + D * q1) % p = (a + D * q2) % p := heq
        have hdvd : p ∣ (a + D * q2) - (a + D * q1) :=
          (Nat.modEq_iff_dvd' (by gcongr)).1 hm1
        have heq_sub : (a + D * q2) - (a + D * q1) = D * (q2 - q1) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rwa [← heq_sub]
      have hqsub : p ∣ q2 - q1 := hcop.dvd_of_dvd_mul_left hsub
      have hlt : q2 - q1 < p := by omega
      have h0 : q2 - q1 = 0 := Nat.eq_zero_of_dvd_of_lt hqsub hlt
      omega
    · have hsub : p ∣ D * (q1 - q2) := by
        have hm1 : (a + D * q2) % p = (a + D * q1) % p := heq.symm
        have hdvd : p ∣ (a + D * q1) - (a + D * q2) :=
          (Nat.modEq_iff_dvd' (by gcongr)).1 hm1
        have heq_sub : (a + D * q1) - (a + D * q2) = D * (q1 - q2) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rwa [← heq_sub]
      have hqsub : p ∣ q1 - q2 := hcop.dvd_of_dvd_mul_left hsub
      have hlt : q1 - q2 < p := by omega
      have h0 : q1 - q2 = 0 := Nat.eq_zero_of_dvd_of_lt hqsub hlt
      omega
  have himg_sub : (Finset.range p).image g ⊆ Finset.range p := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨q, _, rfl⟩
    exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
  have himg_eq : (Finset.range p).image g = Finset.range p := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injOn hinj]
  have h0_mem : 0 ∈ (Finset.range p).image g := by
    rw [himg_eq, Finset.mem_range]; omega
  rcases Finset.mem_image.1 h0_mem with ⟨q0, hq0_mem, hq0_eq⟩
  have hq0_dvd : p ∣ a + D * q0 := Nat.dvd_of_mod_eq_zero hq0_eq
  rw [← Finset.add_sum_erase _ _ hq0_mem, if_pos hq0_dvd]
  have hrest : ∀ q ∈ (Finset.range p).erase q0,
      (if p ∣ a + D * q then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) = (1 : ℝ) := by
    intro q hq
    have hmem := Finset.mem_of_mem_erase hq
    have hne := Finset.ne_of_mem_erase hq
    rw [if_neg]
    intro hdvd
    have hmod0 : g q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    exact hne (hinj hmem hq0_mem (hmod0.trans hq0_eq.symm))
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hq0_mem,
    Finset.card_range, nsmul_eq_mul, mul_one]
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  calc
    ((p : ℝ) - 1) / ((p : ℝ) - 2) + ((p : ℝ) - 1)
        = (((p : ℝ) - 1) + ((p : ℝ) - 1) * ((p : ℝ) - 2)) / ((p : ℝ) - 2) := by
            field_simp [hp2]
    _ = (p : ℝ) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
            field_simp [hp0, hp2]
            ring

private lemma list_prod_pos_of_ge3 (l : List ℕ) (hl : ∀ q ∈ l, 3 ≤ q) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons q tl ih =>
    have hq : 3 ≤ q := hl q (by simp)
    have htl : 0 < tl.prod := ih (fun x hx => hl x (by simp [hx]))
    exact Nat.mul_pos (by omega) htl

private lemma coprime_list_prod (p : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, Nat.Coprime p q) :
    Nat.Coprime p l.prod := by
  induction l with
  | nil => simp
  | cons q tl ih =>
    simp only [List.prod_cons]
    exact Nat.Coprime.mul_right (hl q (by simp)) (ih (fun x hx => hl x (by simp [hx])))

lemma fP_shift_sum (P : List ℕ) (hP : ∀ p ∈ P, 3 ≤ p) (hcop : P.Pairwise Nat.Coprime) :
    ∀ a : ℕ, ∑ r ∈ Finset.range P.prod, fP P (a + r) = (P.prod : ℝ) * blockMean P := by
  induction P with
  | nil =>
    intro a
    simp [fP, blockMean]
  | cons p Ps ih =>
    intro a
    simp only [List.pairwise_cons] at hcop
    have hp3 : 3 ≤ p := hP p (by simp)
    have hPs3 : ∀ q ∈ Ps, 3 ≤ q := fun q hq => hP q (by simp [hq])
    have ih' := ih hPs3 hcop.2
    let D : ℕ := Ps.prod
    have hD_pos : 0 < D := list_prod_pos_of_ge3 Ps hPs3
    have hpD_cop : Nat.Coprime p D := coprime_list_prod p Ps hcop.1
    have hsplit : ∑ r ∈ Finset.range (p * D), fP (p :: Ps) (a + r) =
        ∑ r0 ∈ Finset.range D, ∑ q ∈ Finset.range p, fP (p :: Ps) (a + (D * q + r0)) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => D * x.2 + x.1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
        nlinarith
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_product, Finset.mem_range] at hx1 hx2
        have hx2_eq : x1.2 = x2.2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : D * (x1.2 + 1) ≤ D * x2.2 := Nat.mul_le_mul_left D hlt
            nlinarith
          · have : D * (x2.2 + 1) ≤ D * x1.2 := Nat.mul_le_mul_left D hgt
            nlinarith
        have hx1_eq : x1.1 = x2.1 := by rw [hx2_eq] at heq; omega
        exact Prod.ext hx1_eq hx2_eq
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨(r % D, r / D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt r hD_pos),
          Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hD_pos).2 (by simpa [mul_comm] using hr))⟩,
          ?_⟩
        dsimp only
        linarith [Nat.div_add_mod r D]
      · intro _ _; rfl
    have hprod_eq : (p :: Ps).prod = p * D := rfl
    rw [hprod_eq, hsplit]
    have hinner : ∀ r0 : ℕ, ∑ q ∈ Finset.range p, fP (p :: Ps) (a + (D * q + r0)) =
        fP Ps (a + r0) * ((p : ℝ) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) := by
      intro r0
      have hterm : ∀ q : ℕ, fP (p :: Ps) (a + (D * q + r0)) =
          (if p ∣ (a + r0) + D * q then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) * fP Ps (a + r0) := by
        intro q
        simp only [fP, List.map_cons, List.prod_cons,
          show a + (D * q + r0) = (a + r0) + D * q by omega]
        congr 2
        refine List.map_congr_left ?_
        intro q' hq'
        have hq'D : q' ∣ D := List.dvd_prod hq'
        have hdvd_iff : q' ∣ (a + r0) + D * q ↔ q' ∣ a + r0 := by
          rw [Nat.dvd_add_left (dvd_mul_of_dvd_left hq'D q)]
        simp [hdvd_iff]
      simp_rw [hterm]
      rw [← Finset.sum_mul, single_residue_sum p D (a + r0) hp3 hpD_cop, mul_comm]
    simp_rw [hinner]
    rw [← Finset.sum_mul, ih' a]
    have hb : blockMean (p :: Ps) = (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) * blockMean Ps := rfl
    rw [hb]
    change (Ps.prod : ℝ) * blockMean Ps * ((p : ℝ) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) =
      ((p * Ps.prod : ℕ) : ℝ) * ((1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) * blockMean Ps)
    rw [Nat.cast_mul]
    ring

def P9 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29]

private lemma P9_nodup : P9.Nodup := by decide
private lemma P9_coprime : P9.Pairwise Nat.Coprime := by decide
private lemma P9_primes : ∀ p ∈ P9, Nat.Prime p ∧ 3 ≤ p := by
  intro p hp
  have h : P9.all (fun p => decide (Nat.Prime p ∧ 3 ≤ p)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.1 h) p hp)

lemma prod_filter_ge_fP9 (m : ℕ) (hm : 1 ≤ m) :
    fP P9 m ≤ ∏ p ∈ (2 * m).primeFactors.filter (fun p => 2 < p),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  let S := (2 * m).primeFactors.filter (fun p => 2 < p)
  have hge1 : ∀ p ∈ S, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp_real : (2 : ℝ) < p := by exact_mod_cast hp2
    rw [le_div_iff₀ (by linarith)]
    linarith
  let sub : Finset ℕ := P9.toFinset.filter (fun p => p ∣ m)
  have hsub : sub ⊆ S := by
    intro p hp
    simp only [sub, Finset.mem_filter, List.mem_toFinset] at hp
    have hp_info := P9_primes p hp.1
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_info.1, ?_, by omega⟩, by omega⟩
    exact dvd_mul_of_dvd_right hp.2 2
  have hsdiff : (1 : ℝ) ≤ ∏ p ∈ S \ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) (le_refl 1)
      (fun p hp => hge1 p (Finset.sdiff_subset hp))
  have hprod_sub : (∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hnn : 0 ≤ ∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      Finset.prod_nonneg fun p hp => le_trans (by norm_num) (hge1 p (hsub hp))
    calc
      ∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))
          ≤ (∏ p ∈ S \ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
              (∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := le_mul_of_one_le_left hnn hsdiff
      _ = ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := Finset.prod_sdiff hsub
  have hfP_eq : fP P9 m = ∏ p ∈ sub, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    unfold fP
    rw [← List.prod_toFinset _ P9_nodup]
    have hite : ∏ p ∈ P9.toFinset, (if p ∣ m then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
        ∏ p ∈ P9.toFinset.filter (fun p => p ∣ m), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not P9.toFinset (fun p => p ∣ m)]
      have h1 : ∏ p ∈ P9.toFinset.filter (fun p => p ∣ m),
          (if p ∣ m then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
          ∏ p ∈ P9.toFinset.filter (fun p => p ∣ m), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [if_pos (Finset.mem_filter.1 hp).2]
      have h2 : ∏ p ∈ P9.toFinset.filter (fun p => ¬ (p ∣ m)),
          (if p ∣ m then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        rw [if_neg (Finset.mem_filter.1 hp).2]
      rw [h1, h2, mul_one]
    exact hite
  linarith

lemma P9_prod_val : P9.prod = 3234846615 := by decide

lemma blockMean_P9_ge : (15034 / 10000 : ℝ) ≤ blockMean P9 := by
  dsimp [blockMean, P9]
  norm_num

lemma fP9_block_sum (j : ℕ) :
    (15034 / 10000 : ℝ) * (3234846615 : ℝ) ^ 2 * (j : ℝ) ≤
      ∑ r ∈ Finset.range 3234846615, fP P9 (3234846615 * j + r) * ((3234846615 * j + r : ℕ) : ℝ) := by
  have hlower : ∑ r ∈ Finset.range 3234846615,
        fP P9 (3234846615 * j + r) * ((3234846615 * j + r : ℕ) : ℝ) ≥
      ∑ r ∈ Finset.range 3234846615, fP P9 (3234846615 * j + r) * ((3234846615 : ℝ) * (j : ℝ)) := by
    apply Finset.sum_le_sum
    intro r _
    have hf : 0 ≤ fP P9 (3234846615 * j + r) :=
      fP_nonneg P9 (fun p hp => (P9_primes p hp).2) _
    have hcast : (3234846615 : ℝ) * (j : ℝ) ≤ ((3234846615 * j + r : ℕ) : ℝ) := by
      push_cast; linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    exact mul_le_mul_of_nonneg_left hcast hf
  rw [← Finset.sum_mul] at hlower
  have hsum := fP_shift_sum P9 (fun p hp => (P9_primes p hp).2) P9_coprime (3234846615 * j)
  rw [P9_prod_val] at hsum
  let S : ℝ := ∑ r ∈ Finset.range 3234846615, fP P9 (3234846615 * j + r)
  have hsum_ge : (15034 / 10000 : ℝ) * (3234846615 : ℝ) ≤ S := by
    dsimp [S]
    rw [hsum]
    have hmean := blockMean_P9_ge
    push_cast
    nlinarith
  have hnn : (0 : ℝ) ≤ (3234846615 : ℝ) * (j : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg j)
  have hm := mul_le_mul_of_nonneg_right hsum_ge hnn
  have hlower' : S * ((3234846615 : ℝ) * (j : ℝ)) ≤
      ∑ r ∈ Finset.range 3234846615, fP P9 (3234846615 * j + r) * ((3234846615 * j + r : ℕ) : ℝ) := hlower
  have hmul_lhs : (15034 / 10000 : ℝ) * (3234846615 : ℝ) ^ 2 * (j : ℝ) =
      ((15034 / 10000 : ℝ) * (3234846615 : ℝ)) * ((3234846615 : ℝ) * (j : ℝ)) := by ring
  linarith [hm, hlower']

/-! ### 7. Counterexample for `WeakGoldbach.symmetric_vonMangoldt_total_with_3_2_margin_above_2e18` -/

lemma sum_symm_le_full (m : ℕ) (hm : 2 ≤ m) :
    2 * ∑ t ∈ Finset.range (m - 1), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) ≤
      (Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
  have hsplit : ∑ t ∈ Finset.range (m - 1), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) =
      (Λ m : ℝ) ^ 2 + ∑ t ∈ Finset.Icc 1 (m - 2), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) := by
    have h0 : Finset.range (m - 1) = insert 0 (Finset.Icc 1 (m - 2)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero, Nat.add_zero]
    ring
  rw [hsplit]
  have hhalf1 : ∑ t ∈ Finset.Icc 1 (m - 2), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) =
      ∑ a ∈ Finset.Icc 2 (m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
    refine Finset.sum_bij (fun t _ => m - t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha
      refine ⟨m - a, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_Icc] at ht
      congr 2; omega
  have hhalf2 : ∑ t ∈ Finset.Icc 1 (m - 2), (Λ (m - t) : ℝ) * (Λ (m + t) : ℝ) =
      ∑ a ∈ Finset.Icc (m + 1) (2 * m - 2), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
    refine Finset.sum_bij (fun t _ => m + t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 h; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha
      refine ⟨a - m, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_Icc] at ht
      rw [mul_comm]; congr 2; omega
  have hsub : (Finset.Icc 2 (m - 1)) ∪ {m} ∪ Finset.Icc (m + 1) (2 * m - 2) ⊆
      Finset.Icc 1 (2 * m - 1) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
    rcases ha with (⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩ <;> omega
  have hdisj1 : Disjoint (Finset.Icc 2 (m - 1)) ({m} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hdisj2 : Disjoint (Finset.Icc 2 (m - 1) ∪ {m}) (Finset.Icc (m + 1) (2 * m - 2)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at ha1 ha2
    rcases ha1 with ⟨_, _⟩ | rfl <;> omega
  have hpart : (Λ m : ℝ) ^ 2 +
      (∑ a ∈ Finset.Icc 2 (m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) +
      (∑ a ∈ Finset.Icc (m + 1) (2 * m - 2), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) := by
    have hm_term : (Λ m : ℝ) ^ 2 = (Λ m : ℝ) * (Λ (2 * m - m) : ℝ) := by
      have : 2 * m - m = m := by omega
      rw [this, sq]
    have hsum_union : ∑ a ∈ (Finset.Icc 2 (m - 1) ∪ {m}) ∪ Finset.Icc (m + 1) (2 * m - 2),
        (Λ a : ℝ) * (Λ (2 * m - a) : ℝ) =
        (∑ a ∈ Finset.Icc 2 (m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) +
        (Λ m : ℝ) ^ 2 +
        (∑ a ∈ Finset.Icc (m + 1) (2 * m - 2), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) := by
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, ← hm_term]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun a => (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) hsub (fun _ _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    linarith
  linarith

private lemma false_3_2_total_aux (J0 Q : ℕ) (hJ0 : 1 ≤ J0) (hJQ : J0 < Q)
    (hJ0_big : 2 * 10 ^ 18 < 3234846615 * J0)
    (hlogN : Real.log (max ((3234846615 * Q : ℕ) : ℝ) 1) ≤ 60)
    (H : ∀ (m : Nat), 2 * 10 ^ 18 < m →
      (3 / 2 : Real) * Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : Real) - 1) / ((p : Real) - 2)) * (m : Real) ≤
        Finset.sum (Finset.range (m - 1))
          (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
            (ArithmeticFunction.vonMangoldt (m + t) : Real))) :
    (3 / 2 : ℝ) * (15034 / 10000 : ℝ) * (3234846615 : ℝ) ^ 2 *
        ((Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1)) ≤
      60 * ((10565 / 10000 : ℝ) * ((3234846615 * Q : ℕ) : ℝ) + (2 * 10 ^ 9 : ℝ)) +
      2 * (10565 / 10000 : ℝ) ^ 2 * ((3234846615 * Q : ℕ) : ℝ) ^ 2 +
      4 * (10565 / 10000 : ℝ) * (2 * 10 ^ 9 : ℝ) * ((3234846615 * Q : ℕ) : ℝ) +
      (2 * 10 ^ 9 : ℝ) ^ 2 := by
  let D : ℕ := 3234846615
  let N : ℕ := D * Q
  have hlhs_low :
      (3 / 2 : ℝ) * (15034 / 10000 : ℝ) * (D : ℝ) ^ 2 *
          ((Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1)) ≤
      ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range D,
        (3 : ℝ) * Finset.prod ((2 * (D * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((D * j + r : ℕ) : ℝ) := by
    have hblock : ∀ j ∈ Finset.Ico J0 Q,
        (3 : ℝ) * (15034 / 10000 : ℝ) * (D : ℝ) ^ 2 * (j : ℝ) ≤
          ∑ r ∈ Finset.range D,
            (3 : ℝ) * Finset.prod ((2 * (D * j + r)).primeFactors.filter (fun p => 2 < p))
              (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((D * j + r : ℕ) : ℝ) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 : ∀ r ∈ Finset.range D,
          (3 : ℝ) * (fP P9 (D * j + r) * ((D * j + r : ℕ) : ℝ)) ≤
          (3 : ℝ) * Finset.prod ((2 * (D * j + r)).primeFactors.filter (fun p => 2 < p))
            (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((D * j + r : ℕ) : ℝ) := by
        intro r _
        have hm1 : 1 ≤ D * j + r := by dsimp [D]; omega
        have hf := prod_filter_ge_fP9 (D * j + r) hm1
        have hmul := mul_le_mul_of_nonneg_right hf (by positivity : (0 : ℝ) ≤ ((D * j + r : ℕ) : ℝ))
        nlinarith
      have hsum := Finset.sum_le_sum h1
      rw [← Finset.mul_sum] at hsum
      have hb := fP9_block_sum j
      dsimp [D]
      nlinarith
    have hsum := Finset.sum_le_sum hblock
    rw [← Finset.mul_sum] at hsum
    have hIco : ∑ j ∈ Finset.Ico J0 Q, (j : ℝ) =
        ((Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1)) / 2 := by
      have hsub : Finset.Ico J0 Q ∪ Finset.range J0 = Finset.range Q := by
        ext j; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]; omega
      have hdisj : Disjoint (Finset.Ico J0 Q) (Finset.range J0) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Ico, Finset.mem_range] at h1 h2; omega
      have hsum_range : ∀ M : ℕ, 1 ≤ M →
          (2 : ℝ) * ∑ j ∈ Finset.range M, (j : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
        intro M hM
        have hnat : (2 : ℕ) * ∑ j ∈ Finset.range M, j = M * (M - 1) := by
          linarith [Finset.sum_range_id_mul_two M]
        have hreal : (2 : ℝ) * ∑ j ∈ Finset.range M, (j : ℝ) =
            ((2 * ∑ j ∈ Finset.range M, j : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hreal, hnat, Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one]
      have hadd := Finset.sum_union hdisj (f := fun j : ℕ => (j : ℝ))
      rw [hsub] at hadd
      have hQ := hsum_range Q (by omega)
      have hJ := hsum_range J0 hJ0
      have h2 : (2 : ℝ) * ∑ j ∈ Finset.Ico J0 Q, (j : ℝ) =
          (Q : ℝ) * ((Q : ℝ) - 1) - (J0 : ℝ) * ((J0 : ℝ) - 1) := by
        rw [← hQ, ← hJ, hadd]; ring
      linarith [h2]
    rw [hIco] at hsum
    linarith
  have hmid :
      ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range D,
        (3 : ℝ) * Finset.prod ((2 * (D * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((D * j + r : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N,
        ((Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) := by
    have hinj : ∀ j ∈ Finset.Ico J0 Q, ∀ r ∈ Finset.range D,
        (3 : ℝ) * Finset.prod ((2 * (D * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((D * j + r : ℕ) : ℝ) ≤
        (Λ (D * j + r) : ℝ) ^ 2 +
          ∑ a ∈ Finset.Icc 1 (2 * (D * j + r) - 1), (Λ a : ℝ) * (Λ (2 * (D * j + r) - a) : ℝ) := by
      intro j hj r _
      rw [Finset.mem_Ico] at hj
      have hm_gt : 2 * 10 ^ 18 < D * j + r := by dsimp [D]; omega
      have hm_ge : 2 ≤ D * j + r := by omega
      have hH := H (D * j + r) hm_gt
      have hs := sum_symm_le_full (D * j + r) hm_ge
      linarith
    have hsum1 : ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range D,
        (3 : ℝ) * Finset.prod ((2 * (D * j + r)).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((D * j + r : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range D,
          ((Λ (D * j + r) : ℝ) ^ 2 +
            ∑ a ∈ Finset.Icc 1 (2 * (D * j + r) - 1),
              (Λ a : ℝ) * (Λ (2 * (D * j + r) - a) : ℝ)) :=
      Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun r hr => hinj j hj r hr))
    let f : ℕ → ℝ := fun m =>
      (Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)
    have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m =>
      add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    have hmap : ∑ j ∈ Finset.Ico J0 Q, ∑ r ∈ Finset.range D, f (D * j + r) ≤
        ∑ m ∈ Finset.Icc 1 N, f m := by
      have hrow : ∀ j ∈ Finset.Ico J0 Q,
          ∑ r ∈ Finset.range D, f (D * j + r) =
            ∑ m ∈ (Finset.range D).image (fun r => D * j + r), f m := by
        intro j _
        rw [Finset.sum_image]
        intro r1 _ r2 _ heq; dsimp only at heq; omega
      have hbi : ∑ j ∈ Finset.Ico J0 Q, ∑ m ∈ (Finset.range D).image (fun r => D * j + r), f m =
          ∑ m ∈ (Finset.Ico J0 Q).biUnion (fun j => (Finset.range D).image (fun r => D * j + r)), f m := by
        symm
        apply Finset.sum_biUnion
        intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_image, Finset.mem_range] at hm1 hm2
        rcases hm1 with ⟨r1, hr1, rfl⟩
        rcases hm2 with ⟨r2, hr2, heq⟩
        exact hne (by omega)
      rw [Finset.sum_congr rfl hrow, hbi]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_range] at hm
        rcases hm with ⟨j, hj, r, hr, rfl⟩
        simp only [Finset.mem_Icc]
        dsimp [N]
        have hpos : 0 < D * j := Nat.mul_pos (by dsimp [D]; omega) (by omega)
        have hle : D * j + r ≤ D * j + (D - 1) := by omega
        have hmul : D * (j + 1) ≤ D * Q := Nat.mul_le_mul_left D hj.2
        have : D * j + D = D * (j + 1) := by ring
        omega
      · intro m _ _; exact hf_nn m
    exact hsum1.trans hmap
  have hdiag := diag_vonMangoldt_sq_sum_le N
  have hdbl := double_vonMangoldt_sum_le N (by dsimp [N, D]; omega)
  have hrhs_up :
      ∑ m ∈ Finset.Icc 1 N,
        ((Λ m : ℝ) ^ 2 + ∑ a ∈ Finset.Icc 1 (2 * m - 1), (Λ a : ℝ) * (Λ (2 * m - a) : ℝ)) ≤
      60 * ((10565 / 10000 : ℝ) * (N : ℝ) + (2 * 10 ^ 9 : ℝ)) +
      2 * (10565 / 10000 : ℝ) ^ 2 * (N : ℝ) ^ 2 +
      4 * (10565 / 10000 : ℝ) * (2 * 10 ^ 9 : ℝ) * (N : ℝ) +
      (2 * 10 ^ 9 : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ m ∈ Finset.Icc 1 N, (Λ m : ℝ) ^ 2) ≤
        60 * ((10565 / 10000 : ℝ) * (N : ℝ) + (2 * 10 ^ 9 : ℝ)) := by
      have hnn : 0 ≤ (10565 / 10000 : ℝ) * (N : ℝ) + (2 * 10 ^ 9 : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_right hlogN hnn
      exact hdiag.trans hm
    linarith
  exact hlhs_low.trans (hmid.trans hrhs_up)

theorem false_3_2_total
    (H : ∀ (m : Nat), 2 * 10 ^ 18 < m →
      (3 / 2 : Real) * Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : Real) - 1) / ((p : Real) - 2)) * (m : Real) ≤
        Finset.sum (Finset.range (m - 1))
          (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
            (ArithmeticFunction.vonMangoldt (m + t) : Real))) : False := by
  have hlogN : Real.log (max ((3234846615 * 10 ^ 16 : ℕ) : ℝ) 1) ≤ 60 := by
    have hmax : max ((3234846615 * 10 ^ 16 : ℕ) : ℝ) 1 = ((3234846615 * 10 ^ 16 : ℕ) : ℝ) :=
      max_eq_left (by norm_num)
    rw [hmax]
    have hexp : ((3234846615 * 10 ^ 16 : ℕ) : ℝ) ≤ Real.exp 60 := by
      have hexp10 : (20000 : ℝ) ≤ Real.exp 10 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 15
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hpow : (20000 : ℝ) ^ 6 ≤ (Real.exp 10) ^ 6 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      have hN_le : ((3234846615 * 10 ^ 16 : ℕ) : ℝ) ≤ 64000000000000000000000000 := by norm_num
      exact hN_le.trans hpow
    exact (Real.log_le_iff_le_exp (by norm_num)).2 hexp
  have hchain := false_3_2_total_aux (10 ^ 9) (10 ^ 16)
    (by norm_num) (by norm_num) (by norm_num) hlogN H
  norm_num at hchain

theorem false_3_2_offdiag
    (H : ∀ (m : Nat), 2 * 10 ^ 18 < m →
      (3 / 2 : Real) *
          Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
            (fun p => ((p : Real) - 1) / ((p : Real) - 2)) *
          (m : Real)
        <= Finset.sum ((Finset.range (m - 1)).erase 0)
            (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
              (ArithmeticFunction.vonMangoldt (m + t) : Real))) : False := by
  apply false_3_2_total
  intro m hm
  have h1 := H m hm
  have hsub : Finset.sum ((Finset.range (m - 1)).erase 0)
      (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
        (ArithmeticFunction.vonMangoldt (m + t) : Real)) ≤
      Finset.sum (Finset.range (m - 1))
        (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
          (ArithmeticFunction.vonMangoldt (m + t) : Real)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
      (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  exact h1.trans hsub

end WeakGoldbach32MarginDisproof

theorem solution :
    ¬ (∀ (m : Nat), 2 * 10 ^ 18 < m →
      (3 / 2 : Real) *
          Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
            (fun p => ((p : Real) - 1) / ((p : Real) - 2)) *
          (m : Real)
        <= Finset.sum ((Finset.range (m - 1)).erase 0)
            (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
              (ArithmeticFunction.vonMangoldt (m + t) : Real))) :=
  WeakGoldbach32MarginDisproof.false_3_2_offdiag
