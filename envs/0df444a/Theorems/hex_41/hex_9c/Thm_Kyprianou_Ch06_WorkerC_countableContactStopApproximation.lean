-- Prove2me | Theorems.hex_41.hex_9c.Thm_Kyprianou_Ch06_WorkerC_countableContactStopApproximation
-- name    : Kyprianou.Ch06.WorkerC.countableContactStopApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:20:00.287177+00:00
-- url     : https://prove2.me/theorems/419c63fa-a57c-5cfa-8e86-ae38850991d6
-- title:
--   Decreasing finite-observation stopping approximations to a contact time
-- statement:
--   For a countable deterministic observation grid with adapted eligibility and auxiliary events, suppose eligible times almost surely lie above a given extended time and approximate it arbitrarily closely from above. There are decreasing genuine stopping times in the original filtration, attained at eligible grid times whenever finite, converging almost surely to the given time. The additional adapted test at each selected finite observation is measurable in the stopped information.
-- source:
--   Kyprianou Chapter 6, local-time regeneration in a raw filtration

import Theorems.hex_83.hex_c0.Thm_Kyprianou_Ch06_WorkerC_finiteObservationContactStoppingTime
import Mathlib.Topology.Order.MonotoneConvergence
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Finite raw-filtration observation stops decrease to the infimum of
the eligible countable observations, including the infinite case. -/

theorem Kyprianou.Ch06.WorkerC.countableContactStopApproximation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (D : Set NNReal) (hD : D.Countable)
    (E A : NNReal → Set Omega)
    (hE : ∀ t, @MeasurableSet Omega (F t) (E t))
    (hA : ∀ t, @MeasurableSet Omega (F t) (A t))
    (T : Omega → WithTop NNReal)
    (hApprox : ∀ᵐ w ∂P,
      (∀ t ∈ D, w ∈ E t → T w ≤ (t : WithTop NNReal)) ∧
      (∀ a : NNReal, T w < (a : WithTop NNReal) →
        ∃ t ∈ D, t < a ∧ w ∈ E t)) :
    ∃ R : Nat → Omega → WithTop NNReal,
      (∀ n, IsStopTime F (R n)) ∧
      (∀ w, Antitone (fun n => R n w)) ∧
      (∀ n w, R n w ≠ ⊤ → ∃ t ∈ D, R n w = (t : WithTop NNReal) ∧ w ∈ E t) ∧
      (∀ n, @MeasurableSet Omega (InformationAtStop F (R n))
        {w | R n w ≠ ⊤ ∧ w ∈ A ((R n w).untopD 0)}) ∧
      ∀ᵐ w ∂P, (∀ n, T w ≤ R n w) ∧ Tendsto (fun n => R n w) atTop (nhds (T w)) := by
  sorry
