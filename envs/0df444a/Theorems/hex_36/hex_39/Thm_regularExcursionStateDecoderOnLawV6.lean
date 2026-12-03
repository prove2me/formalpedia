-- Prove2me | Theorems.hex_36.hex_39.Thm_regularExcursionStateDecoderOnLawV6
-- name    : regularExcursionStateDecoderOnLawV6
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T22:20:22.95458+00:00
-- url     : https://prove2.me/theorems/363964bb-5577-5165-a5b7-570946ded183
-- title:
--   regularExcursionStateDecoderOnLawV6
-- statement:
--   Automatically extracted helper theorem regularExcursionStateDecoderOnLawV6 from oversized parent candidate 5034a222a32512a1979eb4b455b78a3a29f0f49353056ae2d8faf7133150e22c.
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

theorem regularExcursionStateDecoderOnLawV6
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
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else
        (((life w).untopD 0 - s : NNReal) : WithTop NNReal),
        term w,
        ((config w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1 - s, a.2)))
    ∀ s : NNReal,
      ∃ decode : (NNReal → ℝ × ℝ × NNReal) →
          WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2),
        Measurable decode ∧
        (∀ᵐ w ∂P, decode (OriginalLocalTimeTriple X L w) = actual w) ∧
        (∀ᵐ w ∂P, (s : WithTop NNReal) < life w →
          decode (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w) = tail s w) := by sorry
