-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.finite_pinsker
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:48:11.450168+00:00
-- url     : https://prove2.me/submissions/f5a33eb4-05fa-4d41-a1fc-7b05b17d255a

import Mathlib
import Theorems.hex_a7.hex_bf.Thm_BanditAlgorithm_bernoulli_relative_entropy_pinsker

namespace RDPFPK

/-- Log-sum inequality on a finite set. -/
lemma log_sum {n : ℕ} (S : Finset (Fin n)) (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 < b j) :
    (∑ j ∈ S, a j) * Real.log ((∑ j ∈ S, a j) / ∑ j ∈ S, b j) ≤ ∑ j ∈ S, a j * Real.log (a j / b j) := by
  set A := ∑ j ∈ S, a j
  set B := ∑ j ∈ S, b j
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ S) => ha j) with hA | hA
  · -- A = 0: all a j = 0 on S
    have hz : ∀ j ∈ S, a j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp hA.symm
    have hA0 : A = 0 := hA.symm
    rw [hA0, zero_mul]
    rw [Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]]
  · have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hA
    have hB : 0 < B := Finset.sum_pos (fun j _ => hb j) hSne
    -- each term: a log(a/b) ≥ a log(A/B) + a - (A/B) b
    have term : ∀ j ∈ S, a j * Real.log (A / B) + a j - A / B * b j ≤ a j * Real.log (a j / b j) := by
      intro j _
      rcases eq_or_lt_of_le (ha j) with h0 | h0
      · rw [← h0]; simp; exact mul_nonneg (div_pos hA hB).le (hb j).le
      · have hx : 0 < A * b j / (B * a j) := div_pos (mul_pos hA (hb j)) (mul_pos hB h0)
        have hl := Real.log_le_sub_one_of_pos hx
        have e : Real.log (A * b j / (B * a j)) = Real.log (A / B) - Real.log (a j / b j) := by
          rw [Real.log_div (mul_pos hA (hb j)).ne' (mul_pos hB h0).ne',
            Real.log_mul hA.ne' (hb j).ne', Real.log_mul hB.ne' h0.ne',
            Real.log_div hA.ne' hB.ne', Real.log_div h0.ne' (hb j).ne']
          ring
        rw [e] at hl
        have e2 : a j * (A * b j / (B * a j)) = A / B * b j := by field_simp
        have := mul_le_mul_of_nonneg_left hl h0.le
        nlinarith
    have hs := Finset.sum_le_sum term
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
    have : A / B * B = A := div_mul_cancel₀ A hB.ne'
    linarith

end RDPFPK

open RDPFPK in
theorem solution {n : ℕ} (p q : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ j, 0 < q j) :
    (∑ j, |p j - q j|) ^ 2 ≤ 2 * ∑ j, p j * Real.log (p j / q j) := by
  classical
  set A := Finset.univ.filter (fun j : Fin n => q j ≤ p j)
  set Ac := Finset.univ.filter (fun j : Fin n => ¬ q j ≤ p j)
  set P := ∑ j ∈ A, p j
  set Q := ∑ j ∈ A, q j
  have hPc : ∑ j ∈ Ac, p j = 1 - P := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => q j ≤ p j) p
    rw [hp.2] at this; simp only [P, A, Ac]; linarith
  have hQc : ∑ j ∈ Ac, q j = 1 - Q := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => q j ≤ p j) q
    rw [hq.2] at this; simp only [Q, A, Ac]; linarith
  have hL1 : ∑ j, |p j - q j| = 2 * (P - Q) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => q j ≤ p j)]
    have h1 : ∑ j ∈ A, |p j - q j| = P - Q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : q j ≤ p j := (Finset.mem_filter.mp hj).2
      exact abs_of_nonneg (by linarith)
    have h2 : ∑ j ∈ Ac, |p j - q j| = (1 - Q) - (1 - P) := by
      rw [← hPc, ← hQc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : ¬ q j ≤ p j := (Finset.mem_filter.mp hj).2
      rw [abs_of_neg (by linarith)]; ring
    simp only [A, Ac] at h1 h2
    rw [h1, h2]; ring
  have hKL : P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) ≤
      ∑ j, p j * Real.log (p j / q j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => q j ≤ p j)]
    have l1 := log_sum A p q hp.1 hqpos
    have l2 := log_sum Ac p q hp.1 hqpos
    rw [hPc, hQc] at l2
    exact add_le_add l1 l2
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => hp.1 j
  have hP1 : P ≤ 1 := by
    have : 0 ≤ ∑ j ∈ Ac, p j := Finset.sum_nonneg fun j _ => hp.1 j
    linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => (hqpos j).le
  have hQ1 : Q ≤ 1 := by
    have : 0 ≤ ∑ j ∈ Ac, q j := Finset.sum_nonneg fun j _ => (hqpos j).le
    linarith
  have hPQ : Q ≤ P := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
  -- KL ≥ 0
  have hKL0 : 0 ≤ ∑ j, p j * Real.log (p j / q j) := by
    have := log_sum Finset.univ p q hp.1 hqpos
    rw [hp.2, hq.2] at this; simpa using this
  rcases eq_or_lt_of_le hQ0 with hQz | hQz
  · -- Q = 0 ⇒ A = ∅ ⇒ P = 0
    have hAe : A = ∅ := by
      by_contra h
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have : q j ≤ Q := Finset.single_le_sum (fun k _ => (hqpos k).le) hj
      linarith [hqpos j]
    have : P = 0 := by simp only [P, hAe, Finset.sum_empty]
    rw [hL1, this, ← hQz]; simp; linarith
  rcases eq_or_lt_of_le hQ1 with hQo | hQo
  · -- Q = 1 ⇒ Ac = ∅ ⇒ P = 1
    have hAe : Ac = ∅ := by
      by_contra h
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have : q j ≤ 1 - Q := by rw [← hQc]; exact Finset.single_le_sum (fun k _ => (hqpos k).le) hj
      linarith [hqpos j]
    have : P = 1 := by
      have := hPc; rw [hAe, Finset.sum_empty] at this; linarith
    rw [hL1, this, hQo]; simp; linarith
  have hpin := BanditAlgorithm.bernoulli_relative_entropy_pinsker P Q ⟨hP0, hP1⟩ ⟨hQz, hQo⟩
  unfold BanditAlgorithm.bernoulliRelativeEntropy at hpin
  rw [hL1]
  nlinarith
