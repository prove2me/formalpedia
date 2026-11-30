-- Prove2me | Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_Bridges_independentClockSampledDifferenceLimitV2
-- name    : Kyprianou.Ch06.Bridges.independentClockSampledDifferenceLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:56:29.668959+00:00
-- url     : https://prove2.me/theorems/1eb6bab2-7642-5559-bb66-9e819d7a195b
-- title:
--   Independent clocks preserve almost sure sampled difference limits
-- statement:
--   Measurable countable grid evaluation gives a measurable convergence event on the time-path product, so the independent-clock section theorem applies.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- Independent random sampling preserves almost-sure limits of differences
of countably indexed path observations. -/
theorem Kyprianou.Ch06.Bridges.independentClockSampledDifferenceLimitV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (s : Nat → Nat → NNReal) (a b : Nat → NNReal → Nat)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hf : ∀ t, ∀ᵐ w ∂P,
      Tendsto (fun n => X (s n (a n t)) w-X (s n (b n t)) w) atTop (𝓝 0)) :
    ∀ᵐ w ∂P,
      Tendsto (fun n => X (s n (a n (e w))) w-X (s n (b n (e w))) w)
        atTop (𝓝 0) := by
  sorry
