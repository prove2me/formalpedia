-- Prove2me | Theorems.hex_40.hex_1e.Thm_Kyprianou_Ch06_WorkerC2_monotoneContactCountVersion
-- name    : Kyprianou.Ch06.WorkerC2.monotoneContactCountVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:17:18.30113+00:00
-- url     : https://prove2.me/theorems/401e2d13-a5eb-5637-bc53-6081becf056c
-- title:
--   Adapted globally monotone locally constant contact count version
-- statement:
--   An adapted contact count that is almost surely locally finite has an adapted version that is monotone and locally constant from the right on every sample path, and agrees simultaneously at all times with the chronological count almost surely.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii).

import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.monotoneContactCountVersion {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hComplete : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (C : Omega → Set NNReal)
    (hFin : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite)
    (hCount : ∀ t, Measurable[F t] (fun w => (C w ∩ Ioc 0 t).ncard)) :
    ∃ N : NNReal → Omega → Nat,
      (∀ t, Measurable[F t] (N t)) ∧
      (∀ w, Monotone (fun t => N t w)) ∧
      (∀ᵐ w ∂P, ∀ t, N t w = (C w ∩ Ioc 0 t).ncard) ∧
      (∀ w t, ∀ᶠ u in nhdsWithin t (Ici t), N u w = N t w) := by
  sorry
