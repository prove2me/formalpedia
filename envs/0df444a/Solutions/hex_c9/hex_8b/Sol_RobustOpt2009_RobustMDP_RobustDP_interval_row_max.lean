-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_row_max
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:28.664658+00:00
-- url     : https://prove2.me/submissions/84b0a0b5-6600-4cf6-8455-7099cb33f3b2

import Mathlib

theorem solution (pn δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ pn) (hδ2 : δ ≤ 1 - pn)
    (v : Fin 2 → ℝ) :
    let S : Set (Fin 2 → ℝ) := {p | |p 0 - pn| ≤ δ ∧ p 1 = 1 - p 0}
    S.Nonempty ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin 2) ∧
    IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' S)
      (pn * v 0 + (1 - pn) * v 1 + δ * |v 0 - v 1|) := by
  intro S
  refine ⟨⟨![pn, 1 - pn], by simp [S, hδ0]⟩, ?_, ?_, ?_⟩
  · have h1 : IsClosed {p : Fin 2 → ℝ | |p 0 - pn| ≤ δ} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : Fin 2 → ℝ | p 1 = 1 - p 0} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact h1.inter h2
  · rintro p ⟨hp, hp1⟩
    rw [abs_le] at hp
    refine ⟨?_, ?_⟩
    · intro j
      fin_cases j
      · simp; linarith
      · simp; rw [hp1]; linarith
    · rw [Fin.sum_univ_two, hp1]; ring
  · constructor
    · by_cases hv : v 1 ≤ v 0
      · refine ⟨![pn + δ, 1 - (pn + δ)], ⟨by simp [abs_of_nonneg hδ0], by simp⟩, ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_of_nonneg (by linarith)]; ring
      · refine ⟨![pn - δ, 1 - (pn - δ)], ⟨by simp [abs_of_nonneg hδ0], by simp⟩, ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_of_neg (by linarith)]; ring
    · rintro _ ⟨p, ⟨hp, hp1⟩, rfl⟩
      simp only [Fin.sum_univ_two]
      rw [hp1]
      have key : (p 0 - pn) * (v 0 - v 1) ≤ δ * |v 0 - v 1| := by
        calc (p 0 - pn) * (v 0 - v 1) ≤ |(p 0 - pn) * (v 0 - v 1)| := le_abs_self _
          _ = |p 0 - pn| * |v 0 - v 1| := abs_mul _ _
          _ ≤ δ * |v 0 - v 1| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      nlinarith [key]
