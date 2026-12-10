-- Prove2me | Theorems.hex_40.hex_bf.Thm_Mata2024_Bridges_regulatedLeftGrid
-- name    : Mata2024.Bridges.regulatedLeftGrid
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:50:17.717301+00:00
-- url     : https://prove2.me/theorems/40bfbd66-fbe9-57a9-a70a-2829672af371
-- title:
--   A left-grid quadrature limit under a monotone modulus
-- statement:
--   A local modulus controlled by a monotone function implies convergence of uniform left-grid sums to the interval integral. The monotone increments telescope.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.regulatedLeftGrid (T : ℝ) (hT : 0 ≤ T) (F G : ℝ → ℝ)
    (hI : IntervalIntegrable F volume 0 T)
    (hG : MonotoneOn G (Icc 0 T))
    (hMod : ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      s ≤ t → t-s ≤ d → |F t-F s| ≤ η + (G t-G s)) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1), δ n*F ((k:ℝ)*δ n))
      atTop (𝓝 (∫ t in (0:ℝ)..T,F t)) := by sorry
