-- Prove2me | Theorems.hex_30.hex_da.Thm_Kyprianou_Ch06_WorkerC1_normalisedFiniteStopLevyLaw
-- name    : Kyprianou.Ch06.WorkerC1.normalisedFiniteStopLevyLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:11:51.632606+00:00
-- url     : https://prove2.me/theorems/30dae05a-1f6e-5db6-b5ce-b95f73a84373
-- title:
--   Shifted process under normalised finite stopping event has original Lévy law
-- statement:
--   For an extended stopping time with positive probability of being finite, the shifted increment process under the normalised restriction to the finite stopping event is a real Lévy process with the original law. The finite stopping event is measurable.
-- source:
--   Strong Markov property at an extended stopping time.

import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_82.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_realLevyOfEqualRawPathLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.NullMeasurable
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

theorem Kyprianou.Ch06.WorkerC1.normalisedFiniteStopLevyLaw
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
    (tau : Omega → WithTop NNReal) (hTau : IsStopTime F tau)
    (hPos : P {w | tau w ≠ ⊤} ≠ 0) :
    let S : Set Omega := {w | tau w ≠ ⊤}
    let Q : Measure Omega := (P S)⁻¹ • P.restrict S
    let Y : NNReal → Omega → Real := fun t w => X ((tau w).untopD 0+t) w-X ((tau w).untopD 0) w
    IsProbabilityMeasure Q ∧ IsRealLevyProcess Q Y ∧ MeasurableSet S := by
  sorry
