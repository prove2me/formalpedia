-- Prove2me | Theorems.hex_30.hex_ff.Thm_Noba2021_Bridges_stoppedRemainingIncrementLaw
-- name    : Noba2021.Bridges.stoppedRemainingIncrementLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:28:58.789568+00:00
-- url     : https://prove2.me/theorems/30ff22df-1659-562b-96bb-1130aa8e2737
-- title:
--   Strong Markov law for the increment remaining after a stop
-- statement:
--   For any measurable nonnegative increment test, the integral after an early stop is given by the unconditional model law run for the remaining time.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedRemainingIncrementLaw {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (t : ℝ≥0) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    let A := {ω | τ ω < (t:WithTop ℝ≥0)}
    let s (ω : Ω) := (τ ω).untopD 0
    (∫⁻ ω in A, G (M.X t ω-M.X (s ω) ω) ∂P) =
      ∫⁻ ω in A, ∫⁻ u, G (M.X (t-s ω) u) ∂P ∂P := by sorry
