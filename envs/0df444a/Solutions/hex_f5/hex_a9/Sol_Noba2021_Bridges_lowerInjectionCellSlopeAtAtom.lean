-- Prove2me | solution 1 for Noba2021.Bridges.lowerInjectionCellSlopeAtAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:44:33.98527+00:00
-- url     : https://prove2.me/submissions/0f0a7f1c-d597-4d49-9728-bd35d9a9dee5

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (β j : ℝ) (hj : 0<j)
    (hw : ContinuousAt w 0) (hLower : ∀ z≤0, w z=w 0+β*z)
    (y r : ℕ → ℝ) (hY : Tendsto y atTop (𝓝 0)) (hR : Tendsto r atTop (𝓝 j)) :
    Tendsto (fun n => (w (y n)-w (y n-r n))/r n) atTop (𝓝 β) := by
  have H := hY.sub hR
  simp only [zero_sub] at H
  have ha : ContinuousAt w (-j) := by
    have H' : w=ᶠ[𝓝 (-j)] (fun z => w 0+β*z) := by
      filter_upwards [gt_mem_nhds (show -j<0 by linarith)] with z hz
      exact hLower z hz.le
    have H₀ : w (-j)=w 0+β*(-j) := hLower _ (by linarith)
    rw [ContinuousAt,H₀]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto).congr' H'.symm
  have hW := hw.tendsto.comp hY
  have hW' := ha.tendsto.comp H
  have Hr := (hW.sub hW').div hR hj.ne'
  have hEq : (w 0-w (-j))/j=β := by
    rw [hLower (-j) (by linarith)]
    field_simp [hj.ne'] <;> ring
  change Tendsto (fun n => (w (y n)-w (y n-r n))/r n) atTop (𝓝 ((w 0-w (-j))/j)) at Hr
  rwa [hEq] at Hr
