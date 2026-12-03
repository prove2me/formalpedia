-- Prove2me | Theorems.hex_2c.hex_33.Thm_regularExcursionInverseStoppedContactV6
-- name    : regularExcursionInverseStoppedContactV6
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T22:20:21.781078+00:00
-- url     : https://prove2.me/theorems/2c33e95f-1964-5ad0-8bc7-55b44f442a0c
-- title:
--   regularExcursionInverseStoppedContactV6
-- statement:
--   Automatically extracted helper theorem regularExcursionInverseStoppedContactV6 from oversized parent candidate 5034a222a32512a1979eb4b455b78a3a29f0f49353056ae2d8faf7133150e22c.
-- source:
--   candidate-decomposition:9cdbf706-ccf0-5674-87a0-2e414bc53327:5034a222a32512a1979eb4b455b78a3a29f0f49353056ae2d8faf7133150e22c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem regularExcursionInverseStoppedContactV6
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hRegular : IsRegularFor P X 0 (Set.Ici (0 : Real))) :
    ∀ s : NNReal,
      IsStopTime F (excursionInverseClockV2 L s) ∧
      (∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ ↔
        (s : WithTop NNReal) < totalLocalTimeV2 L w) ∧
      P {w | excursionInverseClockV2 L s w ≠ ⊤ ∧
        X ((excursionInverseClockV2 L s w).untopD 0) w ≠
          runningMaximum X ((excursionInverseClockV2 L s w).untopD 0) w} = 0 := by sorry
