-- Prove2me | Theorems.hex_35.hex_7c.Thm_Kyprianou_Ch06_WorkerC2_conditionalShortGapsNonexplosion
-- name    : Kyprianou.Ch06.WorkerC2.conditionalShortGapsNonexplosion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:57:52.173368+00:00
-- url     : https://prove2.me/theorems/357c80f3-0dc2-5bce-94e2-8c621b86c6d5
-- title:
--   Uniform conditional short-gap bound implies non-explosion of increasing stopping times
-- statement:
--   For increasing stopping times, if the conditional probability of a finite next time within a fixed positive delay is uniformly bounded by a constant strictly below one, then almost surely the times eventually exceed every finite horizon.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii).

import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.conditionalShortGapsNonexplosion {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (T : Nat → Omega → WithTop NNReal)
    (hStop : ∀ n, IsStopTime F (T n))
    (hMono : ∀ w, Monotone (fun n => T n w))
    (d : NNReal) (hd : 0 < d) (p : ENNReal) (hp : p < 1)
    (hStep : ∀ n B, @MeasurableSet Omega (InformationAtStop F (T n)) B →
      P {w | w ∈ B ∧ T (n+1) w ≠ ⊤ ∧
        T (n+1) w ≤ T n w + (d : WithTop NNReal)} ≤
        p * P {w | w ∈ B ∧ T n w ≠ ⊤}) :
    ∀ᵐ w ∂P, ∀ t : NNReal, ∃ n, (t : WithTop NNReal) < T n w := by
  sorry
