-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailSurvivalMonoBoundMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T02:32:17.923953+00:00
-- url     : https://prove2.me/submissions/437c3f0b-9526-40c8-a951-7f9857d87e22

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_6c.hex_4a.Thm_Kyprianou_Ch06_Bridges_priorTailUnionCoverMeasV2
import Theorems.hex_9f.hex_dc.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictOrthogonalMeasV2
import Theorems.hex_9e.hex_bb.Thm_Kyprianou_Ch06_Bridges_priorTailInterEmptyMeasV2
import Theorems.hex_b6.hex_b3.Thm_Kyprianou_Ch06_Bridges_priorTailSurvivalBoundMeasV2
import Theorems.hex_70.hex_e0.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalAntiMonoV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (s t : NNReal) (h : s ≤ t) (A : Set (Measure (NNReal × ExcursionMarkV2))) :
    P {w | (t : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} ∈ A} ≤ P {w | (s : WithTop NNReal) < life w} := by
  have hAll := Kyprianou.Ch06.Bridges.priorTailUnionCoverMeasV2 t
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} := hAll.1
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} := hAll.2.1
  have hInterThm := Kyprianou.Ch06.Bridges.priorTailInterEmptyMeasV2
  have hOrthThm := Kyprianou.Ch06.Bridges.priorTailRestrictOrthogonalMeasV2
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hInter : {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} ∩ {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅ := (hInterThm t).1
  have hBound : P {w | (t : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ t} ∈ A} ≤ P {w | (t : WithTop NNReal) < life w} :=
    Kyprianou.Ch06.Bridges.priorTailSurvivalBoundMeasV2 P life config t A
  have hAnti : P {w | (t : WithTop NNReal) < life w} ≤ P {w | (s : WithTop NNReal) < life w} :=
    Kyprianou.Ch06.Bridges.stoppedSurvivalAntiMonoV2 P life s t h
  have hMeasPriorUse := hMeasPrior
  have hMeasTailUse := hMeasTail
  have hInterUse := hInter
  have hProjUse := hProj
  have hOrthUse := hOrthThm
  have hInterThmUse := hInterThm
  have hAllUse := hAll
  exact le_trans hBound hAnti
