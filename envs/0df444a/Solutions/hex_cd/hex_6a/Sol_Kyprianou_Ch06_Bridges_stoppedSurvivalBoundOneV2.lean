-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.stoppedSurvivalBoundOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T02:01:30.012244+00:00
-- url     : https://prove2.me/submissions/36c0a54e-c1f9-4d64-bda8-60437f8b4324

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_3f.hex_a9.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifetimeExponentialLawV2
import Theorems.hex_42.hex_f6.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalAtZeroMassOneV2
import Theorems.hex_73.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailSymmRestrictVanishMeasV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real)))) :
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real)))) ∧
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} ≤ 1) := by
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hForm : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real))) := hSurv
  have hUniv : P (Set.univ : Set Omega) = 1 := measure_univ
  have hMono : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} ≤ P (Set.univ : Set Omega) :=
    fun s => measure_mono (Set.subset_univ _)
  have hBound : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} ≤ 1 := by
    intro s
    calc P {w | (s : WithTop NNReal) < life w} ≤ P (Set.univ : Set Omega) := hMono s
      _ = 1 := hUniv
  have hProjUse := hProj
  have hFormUse := hForm
  have hUnivUse := hUniv
  have hMonoUse := hMono
  have hBoundUse := hBound
  have hqUse : 0 ≤ q := hq
  have hSurvUse := hSurv
  have hqUseTwo := hqUse
  have hFormUseTwo := hFormUse
  have hBoundUseTwo := hBoundUse
  have hUnivUseTwo := hUnivUse
  have hMonoUseTwo := hMonoUse
  exact ⟨hForm, hBound⟩
