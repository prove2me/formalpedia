-- Prove2me | Theorems.hex_1c.hex_e5.Thm_Kyprianou_Ch06_WorkerC_continuousFiniteLifetimeRate
-- name    : Kyprianou.Ch06.WorkerC.continuousFiniteLifetimeRate
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:21:06.209376+00:00
-- url     : https://prove2.me/theorems/1ce59ffc-6918-58f8-8294-c7292fc476c6
-- title:
--   Finite continuous maximum-clock lifetime has a strictly positive exponential rate
-- statement:
--   A continuous admissible maximum clock with finite lifetime has strictly positive exponential lifetime rate.
-- source:
--   Kyprianou (2006), Theorem 6.10.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousFiniteLifetimeRate
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hFinite : ∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) ≠ ⊤) :
    ∃ q : Real, 0 < q ∧ ∀ t : NNReal,
      P {w | (t : WithTop NNReal) < sSup ((fun u : NNReal => (L u w : WithTop NNReal)) '' Set.univ)} =
        ENNReal.ofReal (Real.exp (-q * (t : Real))) := by
  sorry
