-- Prove2me | Theorems.hex_00.hex_da.Thm_Kyprianou_Ch06_WorkerC_irregularContactsStoppingOnlyV1
-- name    : Kyprianou.Ch06.WorkerC.irregularContactsStoppingOnlyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T06:42:56.664454+00:00
-- url     : https://prove2.me/theorems/00da0586-9d4b-5870-bb6a-ae095f5de454
-- title:
--   Contact recursion with stopping and monotonicity (no short-gap bound)
-- statement:
--   Stopping-only step towards the filtration-corrected strong recursion: build the strict-contact recursion $T_0=0$, $T_{n+1}=sInf$ contacts $>T_n$, with monotonicity and stopping via $0913+1a65$. No short-gap bound; the bound is a separate child. Imports Proved $0913,1a65$ to stay on the main graph.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; stopping-only split of 74ebf29f to keep files small and avoid stranded submissions. T construction via Nat.rec, stopping via delayedContactInGivenFiltration and randomStrictDelayedContactStoppingTime.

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

theorem Kyprianou.Ch06.WorkerC.irregularContactsStoppingOnlyV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    ∃ (T : Nat → Omega → WithTop NNReal), (∀ w : Omega, T 0 w = 0) ∧ (∀ (n : Nat) (w : Omega), T (n + 1) w = sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | T n w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) ∧ (∀ w : Omega, Monotone (fun n => T n w)) ∧ (∀ n : Nat, IsStopTime F (T n)) := by sorry
