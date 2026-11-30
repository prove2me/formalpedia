-- Prove2me | Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
-- name    : Kyprianou.Ch06.WorkerC.delayedContactStopNatural
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:14:31.057078+00:00
-- url     : https://prove2.me/theorems/151f1a6d-96e7-5efb-a09d-ad51f89acae8
-- title:
--   Delayed maximum-contact stopping time in the completed natural filtration
-- statement:
--   The first maximum contact at or after a deterministic delay is a stopping time in the completed natural filtration and is attained at every almost surely finite value.
-- source:
--   Kyprianou (2006), Theorems 3.3 and 6.7, delayed contact construction.

import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Delayed exact maximum contacts are attained stopping times in the
completed natural filtration, by quasi-left-continuity. -/

theorem Kyprianou.Ch06.WorkerC.delayedContactStopNatural {Omega : Type} [MeasurableSpace Omega]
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
    IsStopTime (fun t => F t) C ∧
      (∀ᵐ w ∂P, C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
        X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w) := by
  sorry
