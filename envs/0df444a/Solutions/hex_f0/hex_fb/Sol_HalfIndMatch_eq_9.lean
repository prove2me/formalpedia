-- Prove2me | solution 1 for HalfIndMatch.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:20:49.777807+00:00
-- url     : https://prove2.me/submissions/5a55f3cf-8cb5-403a-b303-7ce127697899

import Mathlib
import Definitions.hex_6f.hex_1b.Def_HalfIndMatch_Lval

open HalfIndMatch

theorem solution (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ C₀ : ℝ, 1 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ (n : ℕ) (p : ℝ), C / n ≤ p → p ≤ 1 - κ →
      (n : ℝ) / Lval n p ≤ (n : ℝ) * p / Real.log C * (Real.log (1 / κ) / (1 - κ)) ∧
        (n : ℝ) * p / Real.log C * (Real.log (1 / κ) / (1 - κ)) ≤ (n : ℝ) * p := by
  set L := Real.log (1 / κ) / (1 - κ) with hL
  have h1κ : 0 < 1 - κ := by linarith
  have hlogk : 0 < Real.log (1 / κ) := Real.log_pos (one_lt_one_div hκ0 hκ1)
  have hLpos : 0 < L := div_pos hlogk h1κ
  refine ⟨Real.exp L, Real.one_lt_exp_iff.mpr hLpos, ?_⟩
  intro C hC n p hp hp1
  have hCpos : 1 < C := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hLpos) hC
  have hlogC : L ≤ Real.log C := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hC
  have hlogCpos : 0 < Real.log C := Real.log_pos hCpos
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [Lval]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos (by linarith) hnR) hp
  have hnp : C ≤ n * p := by rw [div_le_iff₀ hnR] at hp; linarith
  have hlognp : Real.log C ≤ Real.log (n * p) := Real.log_le_log (by linarith) hnp
  have hlognp0 : 0 < Real.log (n * p) := lt_of_lt_of_le hlogCpos hlognp
  have hconv : -Real.log (1 - p) ≤ p * L := by
    set θ := p / (1 - κ) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one h1κ]; exact hp1
    have hc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hκ0)
      (by linarith : (0:ℝ) ≤ 1 - θ) hθ0 (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
    have e : 1 - θ + θ * κ = 1 - p := by rw [hθ]; field_simp; ring
    rw [e] at hc
    have e2 : p * L = -(θ * Real.log κ) := by
      rw [hL, hθ, one_div, Real.log_inv]; field_simp
    linarith
  have hneg : 0 ≤ -Real.log (1 - p) := by
    have : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  constructor
  · unfold Lval
    rw [div_div_eq_mul_div]
    calc (n : ℝ) * (-Real.log (1 - p)) / Real.log (n * p)
        ≤ n * (p * L) / Real.log (n * p) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hconv hnR.le) hlognp0.le
      _ ≤ n * (p * L) / Real.log C :=
          div_le_div_of_nonneg_left (by positivity) hlogCpos hlognp
      _ = n * p / Real.log C * L := by ring
  · rw [div_mul_eq_mul_div, div_le_iff₀ hlogCpos]
    have := mul_le_mul_of_nonneg_left hlogC (by positivity : (0:ℝ) ≤ n * p)
    linarith
