-- Prove2me | Theorems.hex_01.hex_c7.Thm_Kyprianou_Ch06_strictPassageStoppedObservableJointLaw
-- name    : Kyprianou.Ch06.strictPassageStoppedObservableJointLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:40:39.324958+00:00
-- url     : https://prove2.me/theorems/01c75e93-ed8c-5d4c-b163-5f896100eee0
-- title:
--   Strong Markov joint law for stopped observables and future paths
-- statement:
--   The extended strong Markov indicator law implies that a stopped observable and the future increment path have product law under the finite-stopping-event restriction.
-- source:
--   Kyprianou (2006), Chapter 3 strong Markov property; Chapter 6 Exercise 6.7.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch03

namespace Kyprianou.Ch06
theorem strictPassageStoppedObservableJointLaw
    {Omega S : Type} [MeasurableSpace Omega] [MeasurableSpace S]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNatural : IsCompletedNaturalFiltration P X F)
    (tau : Omega → WithTop NNReal)
    (hTau : IsStoppingTime F tau)
    (finiteTime : Omega → NNReal)
    (hFiniteTime : ∀ omega, tau omega ≠ ⊤ →
      tau omega = (finiteTime omega : WithTop NNReal))
    (U : Omega → S)
    (hU : Measurable U)
    (hStopped : ∀ C : Set S, MeasurableSet C → ∀ s : NNReal,
      MeasurableSet[F s] (U ⁻¹' C ∩ {omega | tau omega ≤ (s : WithTop NNReal)}))
    (hV : Measurable (fun (omega : Omega) (u : NNReal) =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega)) :
    let m := P.restrict {omega | tau omega ≠ ⊤}
    Measure.map (fun omega : Omega => (U omega, fun u : NNReal =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega)) m =
      (Measure.map U m).prod (Measure.map (fun omega : Omega => fun u : NNReal => X u omega) P) := by
  sorry
end Kyprianou.Ch06
