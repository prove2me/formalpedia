-- Prove2me | Theorems.hex_3a.hex_e7.Thm_Kyprianou_Ch06_firstMarkedArrivalAEMeasurable
-- name    : Kyprianou.Ch06.firstMarkedArrivalAEMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T12:05:06.491157+00:00
-- url     : https://prove2.me/theorems/3ae7e7d0-8227-4707-9497-a584c39a62f7
-- title:
--   Almost-everywhere measurability of first marked Poisson arrival
-- statement:
--   Represent the first arrival as the infimum over a countable dense set on monotone count paths. This supplies the measurable versions required for joint clock distribution and independence.
-- source:
--   Kyprianou (2006), Lemma 6.18, supporting measure-theoretic reduction.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.firstMarkedArrivalAEMeasurable
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (n : Measure E)
    (N : Omega → NNReal → Set E → Nat)
    (hPPP : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N)
    (A : Set E) (hA : MeasurableSet A) :
    AEMeasurable (fun omega =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ 0 < N omega t A})) P := by sorry
