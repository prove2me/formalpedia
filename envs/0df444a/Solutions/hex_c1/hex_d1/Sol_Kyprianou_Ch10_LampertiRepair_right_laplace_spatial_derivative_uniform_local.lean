-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_laplace_spatial_derivative_uniform_local
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:02:53.791984+00:00
-- url     : https://prove2.me/submissions/a300bd84-c7f4-46f8-a61d-57e56532e1ce

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F D : ℝ → ℝ → ℝ) (t q : ℝ) (ht : 0 ≤ t) (hq : 0 < q)
    (hDer : ∀ s ≥ 0, ∀ z > 0, HasDerivAt (F s) (D s z) z)
    (hRight : ContinuousWithinAt (fun s => D s q) (Ici t) t)
    (hLip : ∀ d > (0 : ℝ), ∃ K ≥ 0, ∀ (s a b : ℝ), d ≤ a → d ≤ b →
      ‖D s a - D s b‖ ≤ K * ‖a-b‖) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi t] t,
      ∀ z : ℝ, ‖z-q‖ < δ → HasDerivAt (F s) (D s z) z ∧ ‖D s z-D t q‖ < ε := by
  intro ε hε
  let d := q/2
  obtain ⟨K,hK,hL⟩ := hLip d (half_pos hq)
  let δ := min (q/2) (ε/(2*(K+1)))
  have hp : 0 < 2*(K+1) := by positivity
  have hδ : 0 < δ := lt_min (half_pos hq) (div_pos hε hp)
  have he : ∀ᶠ s in 𝓝[Ioi t] t, ‖D s q-D t q‖ < ε/2 := by
    have H := hRight.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact (Metric.tendsto_nhds.mp H (ε/2) (half_pos hε)).mono
      (fun s hs => by rwa [dist_eq_norm] at hs)
  refine ⟨δ,hδ,?_⟩
  have hS : ∀ᶠ s in 𝓝[Ioi t] t, t < s := self_mem_nhdsWithin
  filter_upwards [hS,he] with s hs hqS
  intro z hz
  have hd : d < z := by
    have H := hz.trans_le (min_le_left (q/2) (ε/(2*(K+1))))
    rw [Real.norm_eq_abs,abs_lt] at H
    dsimp [d]
    linarith [H.1]
  refine ⟨hDer s (ht.trans hs.le) z ((half_pos hq).trans hd),?_⟩
  have hSmall : K * ‖z-q‖ < ε/2 := by
    have H := hz.trans_le (min_le_right (q/2) (ε/(2*(K+1))))
    have H' := (lt_div_iff₀ hp).mp H
    have hZ : 0 ≤ ‖z-q‖ := norm_nonneg _
    nlinarith
  calc
    ‖D s z-D t q‖ = ‖(D s z-D s q)+(D s q-D t q)‖ := by ring_nf
    _ ≤ ‖D s z-D s q‖+‖D s q-D t q‖ := norm_add_le _ _
    _ ≤ K*‖z-q‖+‖D s q-D t q‖ :=
      add_le_add (hL s z q hd.le (by dsimp [d]; linarith)) le_rfl
    _ < ε := by linarith
