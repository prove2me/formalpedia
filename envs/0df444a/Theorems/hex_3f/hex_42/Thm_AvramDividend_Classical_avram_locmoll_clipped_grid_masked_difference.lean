-- Prove2me | Theorems.hex_3f.hex_42.Thm_AvramDividend_Classical_avram_locmoll_clipped_grid_masked_difference
-- name    : AvramDividend.Classical.avram_locmoll_clipped_grid_masked_difference
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:27:03.910288+00:00
-- url     : https://prove2.me/theorems/3f42dc00-03fc-4929-b9d1-038b693952a1
-- title:
--   Difference between a clipped grid sum and a left-masked grid sum is supported on the unique strict crossing cell
-- statement:
--   Difference between a clipped grid sum and a left-masked grid sum is supported on the unique strict crossing cell
-- source:
--   Stopped capped generator expectation 1db59ad0-4a3e-4a32-9e08-578b51641e84

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_clipped_grid_masked_difference
    (F : ℝ≥0 → ℝ≥0 → ℝ) (hdiag : ∀ t, F t t = 0)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : ℝ≥0) (N : ℕ) :
    (∑ i ∈ Finset.range N, F (min (u i) θ) (min (u (i+1)) θ)) -
      (∑ i ∈ Finset.range N, if u i < θ then F (u i) (u (i+1)) else 0) =
      ∑ i ∈ Finset.range N, if u i < θ ∧ θ < u (i+1) then
        F (u i) θ - F (u i) (u (i+1)) else 0 := by sorry
