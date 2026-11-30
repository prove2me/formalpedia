-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_crossing_weighted_difference_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:16:25.134587+00:00
-- url     : https://prove2.me/submissions/a972a8f8-ea09-401f-8944-05c7947c3daf

import Mathlib
import Theorems.hex_8c.hex_66.Thm_AvramDividend_Classical_avram_locmoll_strict_crossing_sum_abs_bound
open AvramDividend.Classical
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (u : ℕ → ℕ → ℝ≥0) (hu : ∀ n, Monotone (u n)) (θ : ℝ≥0)
    (N : ℕ → ℕ)
    (hmesh : ∀ d > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ∈ Finset.range (N n),
      u n i < θ → θ < u n (i+1) → dist (u n (i+1)) θ < d)
    (Y E A : ℝ≥0 → ℝ) (f : ℝ → ℝ)
    (hY : ContinuousWithinAt Y (Ici θ) θ)
    (hE : ContinuousWithinAt E (Ici θ) θ)
    (he : ∀ r, 0 ≤ E r ∧ E r ≤ 1)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ a, |f a| ≤ M)
    (hLip : ∀ a b, |f a - f b| ≤ K * |a-b|) :
    let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (N n),
      if u n i < θ ∧ θ < u n (i+1) then
        E θ * f (A (u n i)+Y θ) -
          E (u n (i+1)) * f (A (u n i)+Y (u n (i+1))) else 0
    (∀ n, |S n| ≤ 2*M) ∧ Tendsto S atTop (𝓝 0) := by
  classical
  intro S
  have hb (a : ℝ) (r : ℝ≥0) : |E r*f a| ≤ M := by
    rw [abs_mul,abs_of_nonneg (he r).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he r).2).trans (hf a)
  have hdiff (a : ℝ) (r : ℝ≥0) :
      |E θ*f (a+Y θ)-E r*f (a+Y r)| ≤
        M*|E r-E θ|+K*|Y r-Y θ| := by
    rw [show E θ*f (a+Y θ)-E r*f (a+Y r) =
      (E θ-E r)*f (a+Y θ)+E r*(f (a+Y θ)-f (a+Y r)) by ring]
    calc
      _ ≤ |(E θ-E r)*f (a+Y θ)|+|E r*(f (a+Y θ)-f (a+Y r))| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (he r).1,abs_sub_comm (E θ) (E r)]
        apply add_le_add
        · rw [mul_comm M]
          exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
        · have hl := hLip (a+Y θ) (a+Y r)
          rw [show a+Y θ-(a+Y r) = Y θ-Y r by ring,abs_sub_comm (Y θ) (Y r)] at hl
          exact (mul_le_of_le_one_left (abs_nonneg _) (he r).2).trans hl
  constructor
  · intro n
    apply avram_locmoll_strict_crossing_sum_abs_bound (u n) (hu n) θ (N n) _ _ (by linarith)
    intro i hi hl hr
    calc
      _ ≤ |E θ*f (A (u n i)+Y θ)|+|E (u n (i+1))*f (A (u n i)+Y (u n (i+1)))| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (E θ*f (A (u n i)+Y θ))
          (-(E (u n (i+1))*f (A (u n i)+Y (u n (i+1)))))
      _ ≤ _ := by linarith [hb (A (u n i)+Y θ) θ,hb (A (u n i)+Y (u n (i+1))) (u n (i+1))]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let d := ε/(2*(M+K+1))
    have hd : 0 < d := div_pos hε (by linarith)
    obtain ⟨a,ha,hEa⟩ := Metric.continuousWithinAt_iff.mp hE d hd
    obtain ⟨b,hb',hYb⟩ := Metric.continuousWithinAt_iff.mp hY d hd
    obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.mp (hmesh (min a b) (lt_min ha hb'))
    refine ⟨n₀,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero]
    have hsmall : |S n| ≤ (M+K)*d := by
      apply avram_locmoll_strict_crossing_sum_abs_bound (u n) (hu n) θ (N n) _ _
        (mul_nonneg (add_nonneg hM hK) hd.le)
      intro i hi hl hr
      have hc := hn₀ n hn i hi hl hr
      have h1 := hEa (show u n (i+1) ∈ Ici θ from hr.le) (hc.trans_le (min_le_left _ _))
      have h2 := hYb (show u n (i+1) ∈ Ici θ from hr.le) (hc.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at h1 h2
      calc
        _ ≤ M * |E (u n (i+1)) - E θ| + K * |Y (u n (i+1)) - Y θ| := hdiff _ _
        _ ≤ M*d+K*d := add_le_add (mul_le_mul_of_nonneg_left h1.le hM) (mul_le_mul_of_nonneg_left h2.le hK)
        _ = _ := by ring
    apply lt_of_le_of_lt hsmall
    dsimp [d]
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < 2*(M+K+1))]
    nlinarith
