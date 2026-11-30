-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_chi2_ellipsoid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:18.1259+00:00
-- url     : https://prove2.me/submissions/56801c09-b41f-4349-8ba2-97eeaa7e0bf8

import Mathlib

lemma RDPChi.term_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) ≤ x * (x / y - 1) := by
  rcases hx.lt_or_eq with hx | hx
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  · subst hx; simp

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ : ℝ) :
    (∀ p ∈ stdSimplex ℝ (Fin n),
      ∑ j, p j * Real.log (p j / q j) ≤ ∑ j, (p j - q j) ^ 2 / q j) ∧
    {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, (p j - q j) ^ 2 / q j ≤ ρ} ⊆
      {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ} := by
  have key : ∀ p ∈ stdSimplex ℝ (Fin n),
      ∑ j, p j * Real.log (p j / q j) ≤ ∑ j, (p j - q j) ^ 2 / q j := by
    intro p hp
    have h1 : ∑ j, p j * Real.log (p j / q j) ≤ ∑ j, p j * (p j / q j - 1) :=
      Finset.sum_le_sum fun j _ => RDPChi.term_le (p j) (q j) (hp.1 j) (hqpos j)
    have h2 : ∑ j, p j * (p j / q j - 1) = ∑ j, (p j - q j) ^ 2 / q j := by
      have e : ∀ j, (p j - q j) ^ 2 / q j = p j * (p j / q j - 1) - (p j - q j) := by
        intro j; have hqj := (hqpos j).ne'; field_simp
      simp only [e, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, sub_zero]
    linarith
  exact ⟨key, fun p hp => ⟨hp.1, le_trans (key p hp.1) hp.2⟩⟩
