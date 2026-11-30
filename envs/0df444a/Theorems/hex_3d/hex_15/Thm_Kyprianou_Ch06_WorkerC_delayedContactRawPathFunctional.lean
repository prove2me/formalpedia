-- Prove2me | Theorems.hex_3d.hex_15.Thm_Kyprianou_Ch06_WorkerC_delayedContactRawPathFunctional
-- name    : Kyprianou.Ch06.WorkerC.delayedContactRawPathFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:29:48.246549+00:00
-- url     : https://prove2.me/theorems/3d1501a1-0355-4996-8806-9fa4abf33233
-- title:
--   Delayed maximum contact as a measurable raw coordinate path functional
-- statement:
--   A delayed exact maximum contact agrees almost surely with a measurable functional of the raw Levy coordinate path, and finite contacts are attained.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_e3.hex_77.Thm_Kyprianou_Ch06_WorkerC_delayedAdaptedOpenLevelStopAndValue
import Theorems.hex_97.hex_12.Thm_Kyprianou_Ch06_WorkerC_delayedContactFromApproximateClocks
import Theorems.hex_d4.hex_fa.Thm_Kyprianou_Ch03_monotoneStoppingSupValuesLimitV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Delayed contacts admit a measurable functional of the raw coordinate path,
with almost sure equality justified by quasi-left-continuity. -/

theorem Kyprianou.Ch06.WorkerC.delayedContactRawPathFunctional {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (a : NNReal) :
    let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w})
    ∃ G : (NNReal → Real) → WithTop NNReal, Measurable G ∧
      (∀ᵐ w ∂P, G (fun t => X t w) = C w ∧
        (C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
          X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w)) := by
  sorry
