-- Prove2me | Theorems.hex_1a.hex_78.Thm_Kyprianou_Ch06_WorkerC_delayedOpenLevelStopAndValue
-- name    : Kyprianou.Ch06.WorkerC.delayedOpenLevelStopAndValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:05:28.692973+00:00
-- url     : https://prove2.me/theorems/1a786322-1087-5a53-9b64-4888800bf30f
-- title:
--   Delayed open level entrance is a stopping time with finite entrance value above the level
-- statement:
--   Under the Chapter 6 complete right-continuous adapted filtration hypotheses, first passage above a real level after any deterministic delay is a stopping time; a finite passage time is at least the delay and its value is at least the level.
-- source:
--   Kyprianou (2006), Theorem 3.1 and Chapter 6 bounded-supremum argument.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.delayedOpenLevelStopAndValue
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (a : NNReal) (K : Real) :
    let T : Omega → WithTop NNReal := fun w =>
      sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | a ≤ v ∧ K < X v w})
    IsStopTime F T ∧
      (∀ᵐ w ∂P, T w ≠ ⊤ → a ≤ (T w).untopD 0 ∧ K ≤ X ((T w).untopD 0) w) := by
  sorry
