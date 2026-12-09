-- Prove2me | solution 1 for Noba2021.Bridges.upperDividendCellSlopeEventuallyOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:24:17.551289+00:00
-- url     : https://prove2.me/submissions/b0e17ee5-d448-43aa-9a9f-348ae9fd663c

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hUpper : ∀ z≥a, w z=w a+(z-a))
    (y l r : ℕ → ℝ) (hl : ∀ n, 0≤l n)
    (hY : Tendsto y atTop (𝓝 b)) (hR : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, w (y n+l n-r n)-w (y n-r n)=l n := by
  have H := hY.sub hR
  simp only [sub_zero] at H
  have H' := H.eventually (lt_mem_nhds hab)
  filter_upwards [H'] with n hn
  change a<y n-r n at hn
  have hL : a≤y n+l n-r n := by linarith [hl n]
  rw [hUpper _ hL,hUpper _ hn.le]
  ring
