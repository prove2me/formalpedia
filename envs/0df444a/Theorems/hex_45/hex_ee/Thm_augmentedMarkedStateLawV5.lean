-- Prove2me | Theorems.hex_45.hex_ee.Thm_augmentedMarkedStateLawV5
-- name    : augmentedMarkedStateLawV5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T19:09:45.598341+00:00
-- url     : https://prove2.me/theorems/45ee9e48-1835-5eb2-8ad4-8dac12184837
-- title:
--   augmentedMarkedStateLawV5
-- statement:
--   Automatically extracted helper theorem augmentedMarkedStateLawV5 from oversized parent candidate 5e9c00c6f27a8e31f66839e5b715649fcddb56397db14fbc45e02d7e2444ad58.
-- source:
--   candidate-decomposition:7c382c78-95ca-5653-a889-eafacf1f31cf:5e9c00c6f27a8e31f66839e5b715649fcddb56397db14fbc45e02d7e2444ad58

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_f1.hex_cd.Def_augmentedExcursionConfigurationV4
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem augmentedMarkedStateLawV5
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (augmented : Omega → Measure (NNReal × ExcursionMarkV2))
    (hAug : Measurable augmented)
    (n : Measure ExcursionMarkV2)
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n)
      augmented) :
    let Marked := NNReal × ExcursionMarkV2
    let State := Measure Marked × WithTop NNReal × Option ExcursionMarkV2 × Measure Marked
    let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure Marked :=
      fun w => (life w, term w, config w)
    ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
      Q = Measure.map (fun w => (augmented w, life w, term w, config w)) P ∧
      @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 State Marked _ _ Q hQ
        ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n)
        (fun z => z.1) ∧
      Measure.map actual P = Measure.map (fun z : State => z.2) Q := by sorry
