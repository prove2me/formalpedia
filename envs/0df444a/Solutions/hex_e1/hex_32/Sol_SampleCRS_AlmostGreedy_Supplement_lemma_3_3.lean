-- Prove2me | solution 1 for SampleCRS.AlmostGreedy.Supplement.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:42:26.146199+00:00
-- url     : https://prove2.me/submissions/09e8f92e-d20b-4b00-b28a-2891387c00f0

import Mathlib
import Definitions.hex_72.hex_df.Def_SampleCRS_AlmostGreedy_Supplement_threshold

namespace Sol_SCRS_lemma_3_3

open Finset

/-! ### Polynomial inequalities -/

lemma f0_nonneg (m b : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hmb : m + b ≤ 1) :
    0 ≤ 3/8 - 5*m/8 + m^2/2 - m^3/6 + b*(-11/8 + 19*m/8 - m^2 + m^3/3)
      + b^2*(11/8 - m + m^2/2 - m^3/6) := by
  have hc : 0 ≤ 1 - m - b := by linarith
  nlinarith [mul_nonneg hm hb, mul_nonneg hm hc, mul_nonneg hb hc, mul_nonneg (mul_nonneg hm hb) hc,
    sq_nonneg (m - 3/4), sq_nonneg (b - 1/2), sq_nonneg (m + b - 1), mul_nonneg (mul_nonneg hm hm) hc,
    mul_nonneg (mul_nonneg hb hb) hc, mul_nonneg (mul_nonneg hm hm) hb, mul_nonneg (mul_nonneg hb hb) hm]

lemma f01_nonneg (m b : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hmb : m + b ≤ 1) :
    0 ≤ 3/8 - 5*m/8 + m^2/2 - m^3/6 + b*(-11/8 + 19*m/8 - m^2 + m^3/3)
      + b^2*(11/8 - m + m^2/2 - m^3/6)
      + m^2 * (-1/2 + 13*m/24 + b*(1 - m/3) + b^2*(-1/2 + m/6)) := by
  have hc : 0 ≤ 1 - m - b := by linarith
  nlinarith [mul_nonneg hm hb, mul_nonneg hm hc, mul_nonneg hb hc, mul_nonneg (mul_nonneg hm hb) hc,
    sq_nonneg (m - 3/4), sq_nonneg (b - 1/2), sq_nonneg (m + b - 1), mul_nonneg (mul_nonneg hm hm) hc,
    mul_nonneg (mul_nonneg hb hb) hc, mul_nonneg (mul_nonneg hm hm) hb, mul_nonneg (mul_nonneg hb hb) hm]

lemma f_nonneg (m w b : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hmb : m + b ≤ 1) (hw0 : 0 ≤ w)
    (hwm : w ≤ m^2) :
    0 ≤ 3/8 - 5*m/8 + m^2/2 - m^3/6 + b*(-11/8 + 19*m/8 - m^2 + m^3/3)
      + b^2*(11/8 - m + m^2/2 - m^3/6)
      + w * (-1/2 + 13*m/24 + b*(1 - m/3) + b^2*(-1/2 + m/6)) := by
  have h0 := f0_nonneg m b hm hb hmb
  have h1 := f01_nonneg m b hm hb hmb
  rcases le_or_gt 0 (-1/2 + 13*m/24 + b*(1 - m/3) + b^2*(-1/2 + m/6)) with h | h
  · nlinarith [mul_nonneg hw0 h]
  · have : 0 ≤ (m^2 - w) * (-(-1/2 + 13*m/24 + b*(1 - m/3) + b^2*(-1/2 + m/6))) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [this]

/-! ### The ℕ-indexed recursion -/

section Nat
variable (P : ℕ → ℝ)

noncomputable def M (k : ℕ) : ℝ := ∑ j ∈ range k, P j
noncomputable def W (k : ℕ) : ℝ := ∑ j ∈ range k, P j ^ 2
noncomputable def G (k : ℕ) : ℝ := ∏ j ∈ range k, (1 - P j)
noncomputable def H (i k : ℕ) : ℝ := ∏ j ∈ range k, (if i < j then 1 - P j else 1)
noncomputable def T (k : ℕ) : ℝ := ∑ i ∈ range k, P i * (1 - P i) * (H P i k - G P k)

lemma H_succ (i k : ℕ) : H P i (k+1) = H P i k * (if i < k then 1 - P k else 1) := by
  unfold H; rw [prod_range_succ]

lemma H_self (k : ℕ) : H P k k = 1 := by
  unfold H
  apply prod_eq_one
  intro j hj
  have : ¬ k < j := by simp at hj; omega
  simp [this]

lemma T_succ (k : ℕ) :
    T P (k+1) = (1 - P k) * T P k + P k * (1 - P k) * (1 - (1 - P k) * G P k) := by
  unfold T
  rw [sum_range_succ, mul_sum]
  have hG : G P (k+1) = G P k * (1 - P k) := by unfold G; rw [prod_range_succ]
  have hH : H P k (k+1) = 1 := by rw [H_succ, H_self]; simp
  rw [hH, hG]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hik : i < k := by simpa using hi
    rw [H_succ]; simp [hik]; ring
  · ring

noncomputable def B (m w : ℝ) : ℝ := 1 - m + (m^2 - w) * (3 - m) / 6

lemma invariant (hP : ∀ j, 0 ≤ P j ∧ P j ≤ 1) (k : ℕ) (hk : M P k ≤ 1) :
    T P k ≤ 3/8 * M P k - 3/8 * W P k * (1 - M P k) ∧ B (M P k) (W P k) ≤ G P k ∧
      W P k ≤ M P k ^ 2 ∧ 0 ≤ W P k ∧ 0 ≤ M P k := by
  induction k with
  | zero => simp [T, M, W, G, B]
  | succ k ih =>
    have hM : M P (k+1) = M P k + P k := by unfold M; rw [sum_range_succ]
    have hW : W P (k+1) = W P k + P k ^ 2 := by unfold W; rw [sum_range_succ]
    have hG : G P (k+1) = G P k * (1 - P k) := by unfold G; rw [prod_range_succ]
    have hb0 := (hP k).1
    have hb1 := (hP k).2
    rw [hM] at hk
    obtain ⟨hT, hB, hwm, hw0, hm0⟩ := ih (by linarith)
    rw [hM, hW, hG, T_succ]
    set m := M P k
    set w := W P k
    set g := G P k
    set t := T P k
    set b := P k
    have hf := f_nonneg m w b hm0 hb0 hk hw0 hwm
    have h1b : 0 ≤ 1 - b := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have e1 := mul_le_mul_of_nonneg_left hT h1b
      have e2 := mul_le_mul_of_nonneg_left hB (mul_nonneg hb0 (mul_nonneg h1b h1b))
      have e3 := mul_nonneg hb0 hf
      unfold B at e2
      nlinarith [e1, e2, e3]
    · have e2 := mul_le_mul_of_nonneg_left hB h1b
      unfold B at e2 ⊢
      have e4 : 0 ≤ b * (w * (2 - m) / 6 + m^3/6 + m*b/3) := by
        apply mul_nonneg hb0
        have h2m : 0 ≤ 2 - m := by linarith
        have := mul_nonneg hw0 h2m
        have := mul_nonneg hm0 hb0
        have := pow_nonneg hm0 3
        linarith
      nlinarith [e2, e4]
    · nlinarith [mul_nonneg hm0 hb0]
    · positivity
    · linarith

theorem nat_main (hP : ∀ j, 0 ≤ P j ∧ P j ≤ 1) (k : ℕ) (hk : M P k ≤ 1) :
    T P k ≤ 3/8 := by
  obtain ⟨hT, -, -, hw0, -⟩ := invariant P hP k hk
  nlinarith [mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - M P k)]

end Nat

/-! ### Transfer from `Fin n` to `ℕ` -/

lemma sum_fin_filter {n : ℕ} (L : ℕ) (hL : L ≤ n) (φ : ℕ → ℝ) :
    ∑ i ∈ univ.filter (fun i : Fin n => i.val < L), φ i.val = ∑ i ∈ range L, φ i := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < L then φ i else 0) n, ← sum_filter]
  congr 1; ext i; simp; omega

end Sol_SCRS_lemma_3_3

open Sol_SCRS_lemma_3_3 Finset in
open SampleCRS.AlmostGreedy.Supplement in
theorem solution {n : ℕ} (p : Fin n → ℝ) (hp : ValidProb p) (ell : Fin n)
    (hprefix : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ ell), p i) ≤ 1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < ell),
      p i * (1 - p i) * (g p ell (some i) - g p ell none)) ≤ (3 / 8 : ℝ) := by
  set L := ell.val with hLdef
  have hLn : L ≤ n := ell.isLt.le
  set P : ℕ → ℝ := fun j => if h : j < n then p ⟨j, h⟩ else 0 with hPdef
  have hPv : ∀ j : Fin n, P j.val = p j := by intro j; simp [P, j.isLt]
  have hP : ∀ j, 0 ≤ P j ∧ P j ≤ 1 := by
    intro j
    by_cases h : j < n
    · have := hp ⟨j, h⟩
      simp only [P, h, dif_pos]
      exact ⟨this.1, this.2⟩
    · simp [P, h]
  have hgs : ∀ i : Fin n, i < ell → g p ell (some i) = H P i.val L := by
    intro i hi
    have hH : H P i.val L = ∏ k ∈ range n, (if i.val < k ∧ k < L then 1 - P k else 1) := by
      rw [← prod_filter]; unfold H; rw [← prod_filter]
      congr 1; ext j; simp; omega
    unfold g
    rw [if_pos (show afterThreshold (some i) ell from hi), prod_filter, hH,
      ← Fin.prod_univ_eq_prod_range (fun k => if i.val < k ∧ k < L then 1 - P k else 1) n]
    apply prod_congr rfl
    intro j _
    simp only [hPv]
    split_ifs with h1 h2 h2 <;> first | rfl |
      (exfalso; simp only [afterThreshold, Fin.lt_def] at h1 h2; omega)
  have hgn : g p ell none = G P L := by
    have hH : G P L = ∏ k ∈ range n, (if k < L then 1 - P k else 1) := by
      rw [← prod_filter]; unfold G
      congr 1; ext j; simp; omega
    unfold g
    rw [if_pos (show afterThreshold (none : Threshold n) ell from trivial), prod_filter, hH,
      ← Fin.prod_univ_eq_prod_range (fun k => if k < L then 1 - P k else 1) n]
    apply prod_congr rfl
    intro j _
    simp only [hPv]
    split_ifs with h1 h2 h2 <;> first | rfl |
      (exfalso; simp only [afterThreshold, Fin.lt_def, true_and] at h1 h2; omega)
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < ell),
      p i * (1 - p i) * (g p ell (some i) - g p ell none)) = T P L := by
    rw [show (Finset.univ.filter (fun i : Fin n => i < ell)) =
        Finset.univ.filter (fun i : Fin n => i.val < L) by ext i; simp only [mem_filter, mem_univ, true_and]; exact Fin.lt_def]
    rw [show (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L),
        p i * (1 - p i) * (g p ell (some i) - g p ell none)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L),
          (fun k => P k * (1 - P k) * (H P k L - G P L)) i.val by
      apply sum_congr rfl
      intro i hi
      have hi' : i < ell := by
        simp only [mem_filter, mem_univ, true_and] at hi; exact Fin.lt_def.mpr hi
      simp only [hPv, hgs i hi', hgn]]
    exact sum_fin_filter L hLn (fun k => P k * (1 - P k) * (H P k L - G P L))
  have hM : M P L ≤ 1 := by
    have e : M P L = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L), p i := by
      unfold M
      rw [← sum_fin_filter L hLn P]
      apply sum_congr rfl; intro i _; exact hPv i
    rw [e]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hprefix
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact Fin.le_def.mpr (Nat.le_of_lt hi)
    · intro i _ _; exact (hp i).1
  rw [hsum]
  exact nat_main P hP L hM
