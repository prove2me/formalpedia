-- Prove2me | solution 1 for Noba2021.Bridges.gridDividendCellCorrectionVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:46:52.277803+00:00
-- url     : https://prove2.me/submissions/3a28e8b6-4a7d-4e40-8c2d-088ee23b991c

import Theorems.hex_d3.hex_58.Thm_Noba2021_Bridges_upperDividendCellSlopeEventuallyOne
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hUpper : ∀ z≥a, w z=w a+(z-a))
    (y l r : ℕ → ℝ) (hl : ∀ n, 0≤l n)
    (hY : Tendsto y atTop (𝓝 b)) (hR : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 1-(w (y n+l n-r n)-w (y n-r n))/l n = if l n=0 then 1 else 0 := by
  filter_upwards [Noba2021.Bridges.upperDividendCellSlopeEventuallyOne w a b hab hUpper
    y l r hl hY hR] with n hn
  rw [hn]
  by_cases h : l n=0 <;> simp [h]
