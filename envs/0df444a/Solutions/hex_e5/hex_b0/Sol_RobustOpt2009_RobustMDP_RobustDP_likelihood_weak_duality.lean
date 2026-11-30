-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:33:04.838021+00:00
-- url     : https://prove2.me/submissions/b2bb9ae5-d3d9-4365-9cc0-70e8fa28072c

import Mathlib

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ η μ : ℝ) (hη : 0 < η) (v : Fin n → ℝ) (hμ : ∀ j, v j < μ) :
    ∀ p ∈ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, q j * Real.log (q j / p j) ≤ ρ},
      ∑ j, p j * v j ≤ μ + η * (ρ - 1) + η * ∑ j, q j * Real.log (η / (μ - v j)) := by
  intro p ⟨hp, hppos, hL⟩
  have term : ∀ j, -((μ - v j) * p j) - η * (q j * Real.log (q j / p j)) ≤
      η * (q j * Real.log (η / (μ - v j))) - η * q j := by
    intro j
    have ha : 0 < μ - v j := sub_pos.mpr (hμ j)
    set x := (μ - v j) * p j / (η * q j) with hx
    have hxpos : 0 < x := div_pos (mul_pos ha (hppos j)) (mul_pos hη (hqpos j))
    have hlog := Real.log_le_sub_one_of_pos hxpos
    have e : Real.log (η / (μ - v j)) + Real.log (q j / p j) = - Real.log x := by
      rw [hx, Real.log_div (mul_pos ha (hppos j)).ne' (mul_pos hη (hqpos j)).ne',
        Real.log_mul ha.ne' (hppos j).ne', Real.log_mul hη.ne' (hqpos j).ne',
        Real.log_div hη.ne' ha.ne', Real.log_div (hqpos j).ne' (hppos j).ne']
      ring
    have hqx : η * q j * x = (μ - v j) * p j := by
      have := (hqpos j).ne'
      rw [hx]; field_simp
    have hnn : 0 ≤ η * q j * (x - 1 - Real.log x) :=
      mul_nonneg (mul_pos hη (hqpos j)).le (by linarith)
    have : η * (q j * Real.log (η / (μ - v j))) + η * (q j * Real.log (q j / p j)) =
        η * q j * (- Real.log x) := by rw [← e]; ring
    nlinarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => term j
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hq.2, mul_one] at hsum
  have hap : ∑ j, -((μ - v j) * p j) = ∑ j, p j * v j - μ := by
    have : ∑ j, -((μ - v j) * p j) = ∑ j, p j * v j - μ * ∑ j, p j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hp.2, mul_one]
  rw [hap] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hL hη.le]
