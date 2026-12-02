-- Prove2me | Theorems.hex_1a.hex_74.Thm_Kyprianou_Ch06_Bridges_strictTailCylinderFactorisationV2
-- name    : Kyprianou.Ch06.Bridges.strictTailCylinderFactorisationV2
-- status  : Open
-- author  : @WillR
-- created : 2026-12-01T17:04:34.576147+00:00
-- url     : https://prove2.me/theorems/1a74e6b9-ef0d-5bf2-b296-59ff23a10922
-- title:
--   Strict-tail factorisation on finite cylinder events
-- statement:
--   On finite cylinder excursion-mark events, the strict past configuration up to s and the shifted strict future configuration factorise under survival. This is the cylinder core of strict-tail regeneration for e7998f18, before pi-lambda extension.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa and architecture efec16bd. Cylinder factorisation sub-obligation of parent e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.strictTailCylinderFactorisationV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let life := totalLocalTimeV2 L
    let config := preterminalExcursionConfigurationV2 X L
    ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧
        ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)) ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} *
          P {w | (config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} ∈ B} := by
  sorry
