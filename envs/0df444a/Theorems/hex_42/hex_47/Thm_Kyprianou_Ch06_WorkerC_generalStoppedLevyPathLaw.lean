-- Prove2me | Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
-- name    : Kyprianou.Ch06.WorkerC.generalStoppedLevyPathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:32:09.922456+00:00
-- url     : https://prove2.me/theorems/424797b8-b697-5ea4-b341-48c4635cabd7
-- title:
--   General Lévy stopped-path regeneration for an arbitrary filtration
-- statement:
--   For a real Lévy process and any filtration satisfying the Chapter 6 finite-cylinder deterministic-time independence hypothesis, the shifted future path at an extended stopping time has its original law on finite stopped events, independently of those events.
-- source:
--   Kyprianou (2006), Theorem 3.1 and Chapter 6; generalisation of the proved Chapter 3 upper-grid argument.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.generalStoppedLevyPathLaw
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (tau : Omega → WithTop NNReal)
    (hTau : IsStoppingTime F tau)
    (finiteTime : Omega → NNReal)
    (hFiniteTime : ∀ omega, tau omega ≠ ⊤ →
      tau omega = (finiteTime omega : WithTop NNReal)) :
    AEMeasurable (fun omega : Omega => fun u : NNReal =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega) (P.restrict {omega : Omega | tau omega ≠ ⊤}) ∧
    ∀ B : Set Omega, (∀ s : NNReal, MeasurableSet[F s]
      (B ∩ {omega : Omega | tau omega ≤ (s : WithTop NNReal)})) →
      Measure.map (fun omega : Omega => fun u : NNReal =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega)
        (P.restrict (B ∩ {omega : Omega | tau omega ≠ ⊤})) =
      P (B ∩ {omega : Omega | tau omega ≠ ⊤}) • Measure.map (fun omega u => X u omega) P := by
  sorry
