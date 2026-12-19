-- Prove2me | solution 1 for ReputationExit.lemma_B1_finite_expected_exit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:50:59.565155+00:00
-- url     : https://prove2.me/submissions/4ff12388-c719-4185-bc32-8e794af4f052

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false



namespace ReputationExit.FETAux

open Filter Topology Finset

theorem main (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |v t| ≤ B)
    (hexit : Summable (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s)) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
  obtain ⟨B, hB0, hB⟩ := hv
  set P : ℕ → ℝ := fun t => ∏ s ∈ Finset.range (t + 1), f s with hP
  have hP0 : ∀ t, 0 ≤ P t := fun t =>
    Finset.prod_nonneg (fun s _ => (hf s).1)
  set K : ℝ := ∑' t, P t with hK
  have hbound : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ‖(1 - δ) * ∑' t : ℕ, δ ^ t * v t * P t‖ ≤ (1 - δ) * (B * K) := by
    intro δ hδ
    have hδ0 : 0 ≤ δ := hδ.1.le
    have hδ1 : δ ≤ 1 := hδ.2.le
    have hterm : ∀ t, ‖δ ^ t * v t * P t‖ ≤ B * P t := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t),
        abs_of_nonneg (hP0 t)]
      have h1 : δ ^ t ≤ 1 := pow_le_one₀ hδ0 hδ1
      have h2 : δ ^ t * |v t| ≤ B := by
        nlinarith [abs_nonneg (v t), pow_nonneg hδ0 t, hB t]
      exact mul_le_mul_of_nonneg_right h2 (hP0 t)
    have hs : Summable (fun t => B * P t) := hexit.mul_left B
    have hnorm := tsum_of_norm_bounded hs.hasSum hterm
    have htsum : ∑' t, B * P t = B * K := by rw [hK, tsum_mul_left]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [hδ.2])]
    rw [← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (htsum ▸ hnorm) (by linarith [hδ.2])
  have hlim : Tendsto (fun δ : ℝ => (1 - δ) * (B * K)) (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds 0) := by
    have hc : Continuous (fun δ : ℝ => (1 - δ) * (B * K)) := by fun_prop
    have h := hc.tendsto 1
    simp only [sub_self, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hbound δ hδ

end ReputationExit.FETAux


open Filter Set in
theorem solution (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |v t| ≤ B)
    (hexit : Summable (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s)) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) :=
  ReputationExit.FETAux.main f v hf hv hexit
