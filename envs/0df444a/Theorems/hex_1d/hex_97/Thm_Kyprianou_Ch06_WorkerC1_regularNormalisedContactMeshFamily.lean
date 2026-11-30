-- Prove2me | Theorems.hex_1d.hex_97.Thm_Kyprianou_Ch06_WorkerC1_regularNormalisedContactMeshFamily
-- name    : Kyprianou.Ch06.WorkerC1.regularNormalisedContactMeshFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:32:37.19002+00:00
-- url     : https://prove2.me/theorems/1d97ca47-ba5d-4942-90dd-21a9ece299cb
-- title:
--   Regular strict delayed contact meshes have positive normalisations tending to zero
-- statement:
--   For a regular Lévy process construct strict delayed greedy maximum-contact stopping times for a deterministic positive sequence of delays converging to zero. Normalise each mesh by one minus the expected exponential discount of its first positive epoch (zero discount at infinity). These normalising constants are strictly positive and converge to zero.
-- source:
--   Kyprianou (2006), Theorem 6.7; Kingman/Bertoin regenerative-set normalised delayed contact construction.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.regularNormalisedContactMeshFamily
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hRegular : IsRegularFor P X 0 (Set.Ici 0)) :
    ∃ (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal),
      (∀ n, 0 < d n) ∧ Tendsto d atTop (nhds 0) ∧
      (∀ n, 0 < c n) ∧ Tendsto c atTop (nhds 0) ∧
      (∀ n w, T n 0 w = 0) ∧
      (∀ n i w, T n (i+1) w =
        sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
          {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
            r ∈ MaximumContactTimes X w})) ∧
      (∀ n i, IsStopTime F (T n i)) ∧
      (∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) := by
  sorry
