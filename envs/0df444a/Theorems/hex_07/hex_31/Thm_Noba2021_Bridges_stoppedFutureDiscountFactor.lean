-- Prove2me | Theorems.hex_07.hex_31.Thm_Noba2021_Bridges_stoppedFutureDiscountFactor
-- name    : Noba2021.Bridges.stoppedFutureDiscountFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:32:08.53297+00:00
-- url     : https://prove2.me/theorems/07315644-89ba-5cfe-8c6a-e3dba1e5642c
-- title:
--   Expected weighted future payoff factors at stopping
-- statement:
--   Use the stopped observable product law and Fubini to factor a discounted path payoff.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedFutureDiscountFactor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (H : Ω → ℝ) (hH : Measurable[hτ.measurableSpace] H)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) :
    let S := {ω | τ ω ≠ ⊤};
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0;
    (∫ ω in S, H ω * G (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∂P) =
      (∫ ω in S, H ω ∂P) * ∫ ω, G (fun u => M.X u ω) ∂P := by sorry
