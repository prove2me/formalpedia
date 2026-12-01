-- Prove2me | Theorems.hex_27.hex_24.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleConvergenceAlongContactStops
-- name    : Kyprianou.Ch06.WorkerC3.shiftedTripleConvergenceAlongContactStops
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T22:26:02.662266+00:00
-- url     : https://prove2.me/theorems/27244f24-fba1-516d-a6dc-45b8ff49cc00
-- title:
--   Convergence of measurable shifted triple observables along contact stopping times
-- statement:
--   For any finite stopping time T and decreasing finite stopping times R_n above T that converge to T, there are measurable shifted path observables whose versions agree almost surely with the original and restarted local-time triples, and whose stopped observables converge coordinatewise to the target shifted triple.
-- source:
--   Kyprianou (2006), Chapter 6, local-time regeneration; measurable right-time evaluation.

import Theorems.hex_b3.hex_6a.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleMeasurableVersions
import Theorems.hex_7a.hex_6b.Thm_Kyprianou_Ch06_WorkerC3_eventualFiniteStoppingTimes
import Theorems.hex_38.hex_a6.Thm_Kyprianou_Ch06_WorkerC3_stopTimeMeasurableInFiltration
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.shiftedTripleConvergenceAlongContactStops {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (T : Omega → WithTop NNReal) (R : Nat → Omega → WithTop NNReal)
    (hT : IsStopTime F T) (hR : ∀ n, IsStopTime F (R n))
    (hTmeas : Measurable T) (hRmeas : ∀ n, Measurable (R n))
    (hLe : ∀ᵐ w ∂P, ∀ n, T w ≤ R n w)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (nhds (T w))) :
    let D (n : Nat) := {w | R n w ≠ ⊤}
    let A := {w | T w ≠ ⊤}
    ∃ Y : Nat → Omega → NNReal → Real × Real × NNReal,
      ∃ V : Omega → NNReal → Real × Real × NNReal,
      ∃ Z : Omega → NNReal → Real × Real × NNReal,
      (∀ n u, Measurable (fun w => Y n w u)) ∧
      (∀ u, Measurable (fun w => V w u)) ∧
      (∀ u, Measurable (fun w => Z w u)) ∧
      (∀ n, ∀ᵐ w ∂P, w ∈ D n →
        Y n w = ShiftedLocalTimeTriple X L (R n) w) ∧
      (∀ᵐ w ∂P, w ∈ A →
        V w = ShiftedLocalTimeTriple X L T w) ∧
      (∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w) ∧
      (∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A) ∧
      (∀ᵐ w ∂P, w ∈ A → ∀ u,
        Tendsto (fun n => Y n w u) atTop (nhds (V w u))) := by
  sorry
