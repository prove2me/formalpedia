-- Prove2me | Theorems.hex_2c.hex_82.Thm_intrinsicMaximumContactCountAdaptedV1
-- name    : intrinsicMaximumContactCountAdaptedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:11:52.014938+00:00
-- url     : https://prove2.me/theorems/2c820d4b-f2b2-5baa-9e9e-193830bbb93e
-- title:
--   Locally finite maximum-contact counts are naturally adapted
-- statement:
--   For a Lévy path whose positive maximum contacts are locally finite almost surely, the number of contacts by time t is measurable in its completed natural filtration at t, without requiring a marked clock in that filtration.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, intrinsic contact epochs

import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem intrinsicMaximumContactCountAdaptedV1 {Omega : Type} [MeasurableSpace Omega]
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
    ∀ t : NNReal, @Measurable Omega Nat (F t) inferInstance
      (fun w => ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard) := by sorry
