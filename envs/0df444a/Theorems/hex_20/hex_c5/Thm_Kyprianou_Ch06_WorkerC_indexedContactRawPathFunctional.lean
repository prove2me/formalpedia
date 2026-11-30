-- Prove2me | Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
-- name    : Kyprianou.Ch06.WorkerC.indexedContactRawPathFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:35:23.645129+00:00
-- url     : https://prove2.me/theorems/20c571a7-bb87-5268-8141-a925527d5767
-- title:
--   Measurable chronological contact sequence of a Levy path
-- statement:
--   The indexed chronological contact sequence of a locally finite maximum contact set agrees almost surely with a measurable functional of the raw Levy coordinate path.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
import Theorems.hex_3d.hex_15.Thm_Kyprianou_Ch06_WorkerC_delayedContactRawPathFunctional
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The entire indexed chronological contact sequence is almost surely a
measurable function of the raw Lévy coordinate path. -/

theorem Kyprianou.Ch06.WorkerC.indexedContactRawPathFunctional {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (d : Nat → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hFin : ∀ᵐ w ∂P, ∀ t : NNReal,
      ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite) :
    ∃ H : (NNReal → Real) → Nat → WithTop NNReal, Measurable H ∧
      (∀ᵐ w ∂P, ∀ n, H (fun t => X t w) n =
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) := by
  sorry
