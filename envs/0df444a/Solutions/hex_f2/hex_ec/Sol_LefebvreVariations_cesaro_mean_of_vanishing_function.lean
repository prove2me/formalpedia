-- Prove2me | solution 1 for LefebvreVariations.cesaro_mean_of_vanishing_function
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:09:54.902826+00:00
-- url     : https://prove2.me/submissions/cd5c65b4-b507-4b87-a748-9c5cb2e2866d

import Mathlib

open Filter Topology MeasureTheory

theorem solution {δ p : ℝ} (hδ : 0 ≤ δ) (hp : p = 1) {a : ℝ → ℝ}
    (ha_nonneg : ∀ s ∈ Set.Ici δ, 0 ≤ a s) (ha : Tendsto a atTop (𝓝 0))
    (hint : ∀ s ∈ Set.Ici δ, IntegrableOn (fun u => u ^ (p - 1) * a u) (Set.Icc δ s)) :
    Tendsto (fun s => (1 / s ^ p) * ∫ u in δ..s, u ^ (p - 1) * a u) atTop (𝓝 0) := by
  subst hp
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one] at hint ⊢
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds (half_pos hε)))
  set T := max T0 δ with hTdef
  have hδT : δ ≤ T := le_max_right _ _
  have hii : ∀ x y, δ ≤ x → x ≤ y → IntervalIntegrable a volume x y := by
    intro x y hx hxy
    apply IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact (hint y (Set.mem_Ici.2 (hx.trans hxy))).mono_set (Set.Icc_subset_Icc_left hx)
  set C := ∫ u in δ..T, a u with hC
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg hδT
    (fun u hu => ha_nonneg u (Set.mem_Ici.2 hu.1))
  refine ⟨max T (max 1 (2 * C / ε + 1)), fun s hs => ?_⟩
  have hTs : T ≤ s := (le_max_left _ _).trans hs
  have hs1 : 1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hsC : 2 * C / ε + 1 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hspos : 0 < s := by linarith
  have hsplit : ∫ u in δ..s, a u = C + ∫ u in T..s, a u :=
    (intervalIntegral.integral_add_adjacent_intervals (hii δ T le_rfl hδT)
      (hii T s hδT hTs)).symm
  have hI0 : 0 ≤ ∫ u in T..s, a u := intervalIntegral.integral_nonneg hTs
    (fun u hu => ha_nonneg u (Set.mem_Ici.2 (hδT.trans hu.1)))
  have hI1 : ∫ u in T..s, a u ≤ ∫ u in T..s, ε / 2 :=
    intervalIntegral.integral_mono_on hTs (hii T s hδT hTs) intervalIntegrable_const
      (fun u hu => (hT0 u ((le_max_left _ _).trans hu.1)).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI1
  have hCs : 2 * C < ε * s := by
    have := (div_lt_iff₀ hε).1 (by linarith : 2 * C / ε < s)
    linarith
  rw [Real.dist_eq, sub_zero, hsplit, abs_of_nonneg (by positivity)]
  rw [one_div, inv_mul_lt_iff₀ hspos]
  nlinarith
