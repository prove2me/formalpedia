-- Prove2me | solution 1 for Helfgott.norm_le_sobolev_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:05:46.943073+00:00
-- url     : https://prove2.me/submissions/0d8a6f00-06d6-4684-a7c7-1f8d78b984ef

import Mathlib
open Complex MeasureTheory Set Filter
open scoped Real

theorem solution {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {a b γ : ℝ} (hab : a < b) (hγ : γ ∈ Icc a b) :
    ‖f γ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ t in a..b, ‖f' t‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set M := ∫ t in a..b, ‖f' t‖ with hM
  have hmono : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → ∫ u in c..d, ‖f' u‖ ≤ M := fun c d hc hcd hd =>
    intervalIntegral.integral_mono_interval hc hcd hd
      (Eventually.of_forall fun u => norm_nonneg _) (hf'.norm.intervalIntegrable _ _)
  have hpt : ∀ t ∈ Icc a b, ‖f γ‖ ≤ ‖f t‖ + M := by
    intro t ht
    have hftc : ∫ u in t..γ, f' u = f γ - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u) (hf'.intervalIntegrable _ _)
    have h1 : ‖∫ u in t..γ, f' u‖ ≤ M := by
      rcases le_total t γ with h | h
      · exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono t γ ht.1 h hγ.2)
      · rw [intervalIntegral.integral_symm, norm_neg]
        exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono γ t hγ.1 h ht.2)
    rw [hftc] at h1
    calc ‖f γ‖ = ‖f t + (f γ - f t)‖ := by ring_nf
      _ ≤ ‖f t‖ + ‖f γ - f t‖ := norm_add_le _ _
      _ ≤ ‖f t‖ + M := by linarith
  have hint : ∫ _ in a..b, ‖f γ‖ ≤ ∫ t in a..b, (‖f t‖ + M) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hfc.norm.add continuous_const).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hfc.norm.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint
  have hba : 0 < b - a := by linarith
  rw [one_div, ← div_eq_inv_mul, div_add' _ _ _ hba.ne', le_div_iff₀ hba]
  nlinarith
