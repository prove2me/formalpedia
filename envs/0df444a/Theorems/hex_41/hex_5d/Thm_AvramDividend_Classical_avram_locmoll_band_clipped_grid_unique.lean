-- Prove2me | Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
-- name    : AvramDividend.Classical.avram_locmoll_band_clipped_grid_unique
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:04:36.413314+00:00
-- url     : https://prove2.me/theorems/415df47e-34a9-514d-91c7-f200377a2d73
-- title:
--   Clipped uniform grid has exactly one nonempty cell at every positive time through the horizon
-- statement:
--   Clipped uniform grid has exactly one nonempty cell at every positive time through the horizon
-- source:
--   Physical Stieltjes cell construction 26046577-5352-401a-93c1-5e0820265669

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_clipped_grid_unique
    (H θ : ℝ≥0) (hθ : θ ≤ H) (m : ℕ → ℕ) :
    let v : ℕ → ℕ → ℝ≥0 := fun n i => min ((i : ℝ≥0) * H / ((m n : ℝ≥0) + 1)) θ
    ∀ n t, t ∈ Ioc (0 : ℝ) (θ : ℝ) →
      ∃ i ∈ Finset.range (m n + 1), t ∈ Ioc (v n i : ℝ) (v n (i+1) : ℝ) ∧
      ∀ j ∈ Finset.range (m n + 1), t ∈ Ioc (v n j : ℝ) (v n (j+1) : ℝ) → j = i := by sorry
