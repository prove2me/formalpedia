-- Prove2me | Theorems.hex_43.hex_85.Thm_Mata2024_Bridges_drawdownPositiveLevelOccupationNull
-- name    : Mata2024.Bridges.drawdownPositiveLevelOccupationNull
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:22:00.338348+00:00
-- url     : https://prove2.me/theorems/438595a1-2b4f-5ad4-9ad2-08913f0a312c
-- title:
--   Drawdown Positive Level Occupation Null
-- statement:
--   Drawdown Positive Level Occupation Null. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownPositiveLevelOccupationNull {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hLevel : ∀ a : ℝ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), P {ω | M.X t.toNNReal ω = a} = 0)
    (D : ℝ≥0→Ω→ℝ) (hD : Adapted F D)
    (hEq : ∀ᵐ ω ∂P, ∀ t,
      D t ω = LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω)
    (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), D t.toNNReal ω ≠ a := by sorry
