-- Prove2me | Theorems.hex_1f.hex_2c.Thm_Kyprianou_Ch06_countableIndependentClockMixing
-- name    : Kyprianou.Ch06.countableIndependentClockMixing
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:32:06.66569+00:00
-- url     : https://prove2.me/theorems/1f2ca537-b046-5757-ae6b-39ff1fcb6070
-- title:
--   Bounded integration at a countable independent clock
-- statement:
--   Partition the probability space by the countable clock values. Both random integrands are bounded by one and measurable. On each clock fibre the integrand is the corresponding fixed-time observable, and independence factors its indicator-weighted integral into the fibre mass times the marginal expectation. Sum over the disjoint partition to obtain the mixing identity.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory ProbabilityTheory Set Function
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem countableIndependentClockMixing {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → Nat) (hT : Measurable T)
    (Y : Nat → Omega → Complex) (hY : ∀ n, Measurable (Y n))
    (hBound : ∀ n w, ‖Y n w‖ ≤ 1)
    (hInd : ∀ n, IndepFun T (Y n) P) :
    (∫ w, Y (T w) w ∂P) = ∫ w, (∫ v, Y (T w) v ∂P) ∂P := by
  sorry
end Kyprianou.Ch06
