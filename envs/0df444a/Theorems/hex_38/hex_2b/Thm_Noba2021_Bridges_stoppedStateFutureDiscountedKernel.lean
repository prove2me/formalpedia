-- Prove2me | Theorems.hex_38.hex_2b.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernel
-- name    : Noba2021.Bridges.stoppedStateFutureDiscountedKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:39:57.948768+00:00
-- url     : https://prove2.me/theorems/382b6cfe-68da-5f70-9953-ba63d1a65a8f
-- title:
--   Discounted stopping-time factorization with a random starting reserve
-- statement:
--   Apply the exact whole-future strong Markov product law to the pair of the stopping discount and the observed state; an arbitrary nonnegative measurable cash kernel may depend on that state.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedStateFutureDiscountedKernel {Ω A : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (M : Model P F) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → A) (hU : Measurable[hτ.measurableSpace] U)
    (G : A × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G)
    (q : ℝ) (hq : 0 < q) :
    let S := {ω | τ ω ≠ ⊤}
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    (∫⁻ ω in S, ENNReal.ofReal (disc q (τ ω))*G (U ω,V ω) ∂P) =
      ∫⁻ ω in S, ENNReal.ofReal (disc q (τ ω)) *
        (∫⁻ u, G (U ω,fun t => M.X t u) ∂P) ∂P := by sorry
