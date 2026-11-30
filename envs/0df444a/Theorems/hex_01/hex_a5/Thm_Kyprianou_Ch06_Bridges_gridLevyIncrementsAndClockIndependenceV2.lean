-- Prove2me | Theorems.hex_01.hex_a5.Thm_Kyprianou_Ch06_Bridges_gridLevyIncrementsAndClockIndependenceV2
-- name    : Kyprianou.Ch06.Bridges.gridLevyIncrementsAndClockIndependenceV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:12:33.48805+00:00
-- url     : https://prove2.me/theorems/01a5a9b0-8764-5187-8860-055b815bfb76
-- title:
--   IID Lévy grid increments independent of the sampled clock
-- statement:
--   The Lévy finite-increment and stationarity axioms imply iid sampled grid increments. Upgrade the independent-clock finite cylinders to full path independence and apply it to the measurable finite increment event and the grid-clock index.
-- source:
--   Kyprianou (2006), Theorem 6.16 and Exercise 6.9

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A regular positive mesh samples iid Lévy increments, and any measurable
integer-valued function of an independent clock is independent of those increments. -/
theorem Kyprianou.Ch06.Bridges.gridLevyIncrementsAndClockIndependenceV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (G : NNReal → Nat) (hG : Measurable G)
    (d : NNReal) (hd : 0 < d)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let S := fun n : Nat => X ((n : NNReal)*d)
    let Gamma := G ∘ e
    (∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i}) ∧
    (∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i}) := by
  sorry
