-- Prove2me | Theorems.hex_3a.hex_2f.Thm_Mata2024_Bridges_levyStationaryShiftTransformAtomless
-- name    : Mata2024.Bridges.levyStationaryShiftTransformAtomless
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:46:25.596258+00:00
-- url     : https://prove2.me/theorems/3a2fdfa6-0b3f-5937-91c1-6766fb23513d
-- title:
--   LevyStationaryShiftTransformAtomless
-- statement:
--   Apply the whole-path increment law to a measurable functional of the shifted Lévy path.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.levyStationaryShiftTransformAtomless {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (μ : Measure ℝ) [SFinite μ]
    (hLevel : ∀ a : ℝ, ∀ᵐ s ∂μ, P {ω | M.X s.toNNReal ω=a}=0)
    (G : (ℝ≥0→ℝ)→ℝ) (hmG : Measurable G) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂μ,
      M.X s.toNNReal ω+G (fun u => M.X (s.toNNReal+u) ω-M.X s.toNNReal ω)≠a := by sorry
