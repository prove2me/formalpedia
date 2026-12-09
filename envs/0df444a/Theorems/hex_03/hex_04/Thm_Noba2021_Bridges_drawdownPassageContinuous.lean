-- Prove2me | Theorems.hex_03.hex_04.Thm_Noba2021_Bridges_drawdownPassageContinuous
-- name    : Noba2021.Bridges.drawdownPassageContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:24:56.531388+00:00
-- url     : https://prove2.me/theorems/03049fd1-ab28-5245-a636-5f5ef283e6ec
-- title:
--   Continuous drawdown passage levels in unbounded variation
-- statement:
--   Quasi-left continuity transfers through the running maximum, and a negative restart increment increases drawdown.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_4c.hex_80.Thm_Noba2021_Bridges_ubvRestartImmediate
import Theorems.hex_86.hex_3e.Thm_Noba2021_Bridges_passageContinuityFromQLC
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_04.hex_ab.Thm_Noba2021_Bridges_runningSupAlongLeftSequence
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownPassageContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) (Y : ℝ≥0 → Ω → ℝ) (hYa : Adapted F Y)
    (hYr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω)
    (a : ℝ) :
    ∀ᵐ ω ∂P, @ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove Y b ω) a := by sorry
