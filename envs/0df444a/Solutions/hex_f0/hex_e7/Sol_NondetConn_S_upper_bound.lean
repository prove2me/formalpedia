-- Prove2me | solution 1 for NondetConn.S_upper_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:59:57.326752+00:00
-- url     : https://prove2.me/submissions/96cd125e-df63-4724-a382-3f903fb1d9fd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3b.hex_df.Def_NondetConn_S
import Theorems.hex_7b.hex_d6.Thm_NondetConn_lemma_4_3

set_option linter.unusedVariables false

namespace NCSU
open NondetConn

lemma S_one : S 1 ≤ 0 := by
  unfold S
  have h : maxRect 1 ≤ 1 := by
    unfold maxRect
    apply Finset.sup_le
    intro p _
    have hc : Fintype.card (Equiv.Perm (Fin 1)) = 1 := by simp
    have h1 : p.1.card ≤ 1 := (Finset.card_le_univ _).trans hc.le
    have h2 : p.2.card ≤ 1 := (Finset.card_le_univ _).trans hc.le
    calc p.1.card * p.2.card ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := by norm_num
  rcases Nat.eq_zero_or_pos (maxRect 1) with h0 | h0
  · rw [h0]; simp
  · apply Real.logb_nonpos (by norm_num) (by positivity)
    exact_mod_cast h

/-- `ℓ(n) = log₂ n`, `λ(n) = log₂ log₂ n`. -/
lemma lam_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Real.logb 2 (Real.logb 2 n) := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      simp; exact_mod_cast h
    exact Real.logb_nonneg (by norm_num) this

lemma lam_mono (n : ℕ) (hn : 2 ≤ n) :
    Real.logb 2 (Real.logb 2 ((n - 1 : ℕ) : ℝ)) ≤ Real.logb 2 (Real.logb 2 n) := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h; simp
  · have h1 : (1 : ℝ) ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by
        have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
        linarith)]
      simp; exact_mod_cast (by omega : 2 ≤ n - 1)
    apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
    apply Real.logb_le_logb_of_le (by norm_num) (by
      have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      linarith)
    exact_mod_cast Nat.sub_le n 1

lemma ell_mono (n : ℕ) (hn : 2 ≤ n) :
    Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
  apply Real.logb_le_logb_of_le (by norm_num) (by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    linarith)
  exact_mod_cast Nat.sub_le n 1

theorem main (h43 : ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
    (1 + 1 / (4 * (n : ℝ))) * S n ≤ S (n - 1) + 2 * Real.logb 2 n
      + K * Real.logb 2 (Real.logb 2 n)) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      S n ≤ 8 / 5 * n * Real.logb 2 n + K * n * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨K, hK⟩ := h43
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set f : ℕ → ℝ := fun m => 8 / 5 * m * Real.logb 2 m + K' * m * Real.logb 2 (Real.logb 2 m)
    with hf
  have claim : ∀ n : ℕ, 1 ≤ n → S n ≤ f n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [hf, Nat.cast_one, Real.logb_one, mul_zero, Nat.reduceAdd]
        simpa using S_one
      · have ihm := ih hm
        set n := m + 1 with hn'
        have hn2 : 2 ≤ n := by omega
        have hrec := hK n hn2
        have hnm : n - 1 = m := by omega
        rw [hnm] at hrec
        have hnpos : (0 : ℝ) < n := by positivity
        set ℓ := Real.logb 2 (n : ℝ)
        set lamn := Real.logb 2 ℓ
        have hl0 : 0 ≤ lamn := lam_nonneg n (by omega)
        have hℓm : Real.logb 2 (m : ℝ) ≤ ℓ := by
          have := ell_mono n hn2; rw [hnm] at this; exact this
        have hlm : Real.logb 2 (Real.logb 2 (m : ℝ)) ≤ lamn := by
          have := lam_mono n hn2; rw [hnm] at this; exact this
        have hmr : (m : ℝ) = n - 1 := by rw [hn']; push_cast; ring
        have hm0 : (0 : ℝ) ≤ m := by positivity
        -- f(m) ≤ f(n) − (8/5)ℓ − K'λ
        have hfm : f m ≤ f n - 8 / 5 * ℓ - K' * lamn := by
          simp only [hf]
          have a1 : (m : ℝ) * Real.logb 2 m ≤ m * ℓ := mul_le_mul_of_nonneg_left hℓm hm0
          have a2 : (m : ℝ) * Real.logb 2 (Real.logb 2 m) ≤ m * lamn :=
            mul_le_mul_of_nonneg_left hlm hm0
          have a3 : K' * ((m : ℝ) * Real.logb 2 (Real.logb 2 m)) ≤ K' * (m * lamn) :=
            mul_le_mul_of_nonneg_left a2 hK'0
          rw [hmr] at a1 a3 ⊢
          nlinarith
        have hfn : (1 + 1 / (4 * (n : ℝ))) * f n = f n + 2 / 5 * ℓ + K' / 4 * lamn := by
          simp only [hf]; field_simp; ring
        have hKl : K * lamn ≤ K' * lamn := mul_le_mul_of_nonneg_right (le_max_left _ _) hl0
        have key : (1 + 1 / (4 * (n : ℝ))) * S n ≤ (1 + 1 / (4 * (n : ℝ))) * f n := by
          rw [hfn]
          nlinarith
        have hpos : (0 : ℝ) < 1 + 1 / (4 * (n : ℝ)) := by positivity
        exact le_of_mul_le_mul_left key hpos
  exact ⟨K', fun n hn => claim n (by omega)⟩

end NCSU

open NondetConn in
theorem solution : ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
    S n ≤ 8 / 5 * n * Real.logb 2 n + K * n * Real.logb 2 (Real.logb 2 n) :=
  NCSU.main NondetConn.lemma_4_3

