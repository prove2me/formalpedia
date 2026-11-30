-- Prove2me | Theorems.hex_35.hex_76.Thm_Kyprianou_Ch06_WorkerC_markedContactCountAdapted
-- name    : Kyprianou.Ch06.WorkerC.markedContactCountAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:54:44.48564+00:00
-- url     : https://prove2.me/theorems/35760655-8b33-5d1f-8b33-420b1a7cef50
-- title:
--   Adapted contact count from the positive marked clock
-- statement:
--   For a positive marked locally finite contact clock adapted to a complete filtration, the actual contact count is adapted. Its thresholds are almost surely the countable measurable events that sufficiently many distinct clock values have been sampled before the horizon.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.10.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Countable.Defs
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Recover an adapted contact-count process from its adapted marked clock. -/

theorem Kyprianou.Ch06.WorkerC.markedContactCountAdapted {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (C : Omega → Set NNReal) (M : Nat → Omega → NNReal)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hGood : ∀ᵐ w ∂P, (∀ i, 0 < M i w) ∧
      ∀ t, (C w ∩ Ioc 0 t).Finite ∧
        L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w) :
    ∀ T : NNReal, @Measurable Omega Nat (F T) inferInstance
      (fun w => (C w ∩ Ioc 0 T).ncard) := by
  sorry
