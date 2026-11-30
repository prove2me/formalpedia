-- Prove2me | Theorems.hex_20.hex_85.Thm_Kyprianou_Ch06_Bridges_scaleIndependentExponentialClockV2
-- name    : Kyprianou.Ch06.Bridges.scaleIndependentExponentialClockV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:50:46.660665+00:00
-- url     : https://prove2.me/theorems/20859e94-72bc-42e1-8578-8a49074118b3
-- title:
--   Scale an independent exponential clock to every positive rate
-- statement:
--   An independent exponential clock of positive rate p can be multiplied by p/q to obtain an independent clock of any positive rate q on the same probability space. The survival event is exactly the original survival event at q/p times its threshold; independence is preserved by measurable pullback.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.scaleIndependentExponentialClockV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ q : Real, 0 < q →
    let E := fun w => (p/q).toNNReal * e w
    Measurable E ∧
    (∀ t : NNReal, P {w | t < E w} =
      ENNReal.ofReal (Real.exp (-q*(t : Real)))) ∧
    (∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | E w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | E w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) := by
  sorry
