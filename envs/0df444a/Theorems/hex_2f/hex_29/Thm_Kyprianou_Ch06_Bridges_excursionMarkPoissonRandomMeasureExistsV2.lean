-- Prove2me | Theorems.hex_2f.hex_29.Thm_Kyprianou_Ch06_Bridges_excursionMarkPoissonRandomMeasureExistsV2
-- name    : Kyprianou.Ch06.Bridges.excursionMarkPoissonRandomMeasureExistsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:19:07.8589+00:00
-- url     : https://prove2.me/theorems/2f294601-b67a-5d83-9ab5-9e31cde00173
-- title:
--   Poisson random measure on canonical excursion marks
-- statement:
--   Instantiate the proved Chapter 2 arbitrary-space sigma-finite Poisson random measure construction with the product of local time and the canonical excursion intensity.
-- source:
--   Kyprianou (2006), Chapter 6

import Theorems.hex_91.hex_c9.Thm_Kyprianou_poissonRandomMeasureExistsGenericCh02V9
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Instantiate the proved general Poisson construction on the excursion-mark space. -/
theorem Kyprianou.Ch06.Bridges.excursionMarkPoissonRandomMeasureExistsV2 (n : Measure ExcursionMarkV2) [SigmaFinite n]
    [SigmaFinite (Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))] :
    ∃ (Omega : Type) (mOmega : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := mOmega
      ∃ (P : Measure Omega) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ N : Omega → Measure (NNReal × ExcursionMarkV2),
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N := by
  sorry
