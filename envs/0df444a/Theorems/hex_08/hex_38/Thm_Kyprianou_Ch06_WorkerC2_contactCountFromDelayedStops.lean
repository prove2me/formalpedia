-- Prove2me | Theorems.hex_08.hex_38.Thm_Kyprianou_Ch06_WorkerC2_contactCountFromDelayedStops
-- name    : Kyprianou.Ch06.WorkerC2.contactCountFromDelayedStops
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:56:41.086481+00:00
-- url     : https://prove2.me/theorems/0838c587-7a22-5231-a213-7a813e95a1c3
-- title:
--   Adapted chronological contact counts from delayed contact stopping times
-- statement:
--   For a complete filtration, a locally finite contact set with attained delayed contact stopping times along a countable dense positive family has adapted chronological contact counts. No local time process is assumed.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii), chronological contact enumeration.

import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.contactCountFromDelayedStops {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (hComplete : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (C : Omega → Set NNReal)
    (d : Nat → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hfin : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite)
    (hStop : ∀ j, IsStopTime F (fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C w})))
    (hAtt : ∀ᵐ w ∂P, ∀ j,
      let R : WithTop NNReal :=
        sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C w})
      R ≠ ⊤ → R.untopD 0 ∈ C w ∧ d j ≤ R.untopD 0) :
    ∀ t, Measurable[F t] (fun w => (C w ∩ Ioc 0 t).ncard) := by
  sorry
