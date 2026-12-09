-- Prove2me | solution 1 for Noba2021.Bridges.smoothInjectionChordLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:35.612372+00:00
-- url     : https://prove2.me/submissions/1cc28b80-24b2-46b9-9296-c097c53f81b5

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (w d : ℝ → ℝ) (hd : Continuous d)
    (hWD : ∀ x, HasDerivAt w (d x) x)
    (y r : ℕ → ℝ) (hr : ∀ n, 0<r n)
    (hY : Tendsto y atTop (𝓝 0)) (j : ℝ) (hj : 0≤j) (hR : Tendsto r atTop (𝓝 j)) :
    Tendsto (fun n => (w (y n)-w (y n-r n))/r n) atTop
      (𝓝 (if j=0 then d 0 else (w 0-w (-j))/j)) := by
  have H := hY.sub hR
  simp only [zero_sub] at H
  have hw (x : ℝ) : ContinuousAt w x := (hWD x).continuousAt
  by_cases hj₀ : j=0
  · subst j
    simp only [if_true,neg_zero]
    have hpt (n : ℕ) : ∃ c ∈ Ioo (y n-r n) (y n),
        (w (y n)-w (y n-r n))/r n=d c := by
      have hlt : y n-r n<y n := by linarith [hr n]
      obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (f:=w) (f':=d)
        hlt (fun t _ => (hw t).continuousWithinAt) (fun t _ => hWD t)
      refine ⟨c,hc,?_⟩
      rw [he,show y n-(y n-r n)=r n by ring]
    choose c hc he using hpt
    have hcT : Tendsto c atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using H) hY (fun n => (hc n).1.le) (fun n => (hc n).2.le)
    simpa only [he,Function.comp_def] using hd.continuousAt.tendsto.comp hcT
  · rw [if_neg hj₀]
    have H' := (((hw 0).tendsto.comp hY).sub ((hw (-j)).tendsto.comp H)).div hR hj₀
    exact H'
