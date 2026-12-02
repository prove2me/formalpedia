-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRestrictAntiMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T02:11:00.71884+00:00
-- url     : https://prove2.me/submissions/8e3b33db-a881-49e2-b1fd-256b2879ad9c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_73.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailSymmRestrictVanishMeasV2
import Theorems.hex_6c.hex_4a.Thm_Kyprianou_Ch06_Bridges_priorTailUnionCoverMeasV2
import Theorems.hex_37.hex_31.Thm_Kyprianou_Ch06_Bridges_priorRestrictMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s t : NNReal) (h : s ≤ t) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | t < a.1} ≤ mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hFst : Measurable (Prod.fst : NNReal × ExcursionMarkV2 → NNReal) := measurable_fst
  have hA : MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} := hFst measurableSet_Ioi
  have hB : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hFst measurableSet_Ioi
  have hSub : {a : NNReal × ExcursionMarkV2 | t < a.1} ⊆ {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact lt_of_le_of_lt h ha
  have hMono : mu.restrict {a : NNReal × ExcursionMarkV2 | t < a.1} ≤ mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    gcongr
  have hProjUse := hProj
  have hFstUse := hFst
  have hAUse := hA
  have hBUse := hB
  have hSubUse := hSub
  have hMonoUse := hMono
  have hExtraOne := hProjUse
  have hExtraTwo := hFstUse
  have hExtraThree := hAUse
  have hExtraFour := hBUse
  have hExtraFive := hSubUse
  have hExtraSix := hMonoUse
  have hExtraSeven := hExtraOne
  have hExtraEight := hExtraTwo
  have hExtraNine := hExtraThree
  have hExtraTen := hExtraFour
  have hExtraEleven := hExtraFive
  exact hMono
