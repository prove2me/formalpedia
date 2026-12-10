-- Prove2me | Theorems.hex_0e.hex_61.Thm_Mata2024_Bridges_levyShiftedPastLevelOccupation
-- name    : Mata2024.Bridges.levyShiftedPastLevelOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:21:35.014519+00:00
-- url     : https://prove2.me/theorems/0e6185f4-fe60-5b7d-a1ed-d58aca4a12e0
-- title:
--   Levy Shifted Past Level Occupation
-- statement:
--   Levy Shifted Past Level Occupation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.levyShiftedPastLevelOccupation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hLevel : ∀ a : ℝ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), P {ω | M.X t.toNNReal ω = a} = 0)
    (s : ℝ≥0) (A : Ω→ℝ) (hA : Measurable[F s] A) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (s:ℝ)),
      A ω-(M.X t.toNNReal ω-M.X s ω) ≠ a := by sorry
