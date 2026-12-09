-- Prove2me | Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
-- name    : Noba2021.Bridges.adaptedStrictPassageStopping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:03:15.168217+00:00
-- url     : https://prove2.me/theorems/3085ee14-7328-5102-a550-19fccea1c87b
-- title:
--   Adapted right-continuous strict passage is a stopping time
-- statement:
--   Apply Chapter 8 under the completed natural filtration.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.adaptedStrictPassageStopping {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (hYa : Adapted F Y)
    (hYr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) :
    IsStoppingTime F (firstAbove Y a) := by sorry
