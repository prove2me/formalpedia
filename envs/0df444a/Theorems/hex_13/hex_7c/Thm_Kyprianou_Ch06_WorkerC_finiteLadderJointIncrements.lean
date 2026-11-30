-- Prove2me | Theorems.hex_13.hex_7c.Thm_Kyprianou_Ch06_WorkerC_finiteLadderJointIncrements
-- name    : Kyprianou.Ch06.WorkerC.finiteLadderJointIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:26:56.626058+00:00
-- url     : https://prove2.me/theorems/137cca6b-0eeb-59e2-924e-66d4cfc6c605
-- title:
--   Stationary independent joint increments of finite ladder process
-- statement:
--   Stationary independent joint increments of finite ladder process
-- source:
--   Kyprianou (2006), Theorem 6.10

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.finiteLadderJointIncrements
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    (∀ᵐ omega ∂P, ∀ t : NNReal, inverseLocalTime L t omega ≠ ⊤) →
      (∀ s t : NNReal,
        Measure.map (fun omega => ladder (s + t) omega - ladder s omega) P =
          Measure.map (ladder t) P) ∧
      (∀ (k : Nat) (times : Fin (k + 1) → NNReal),
        StrictMono times →
          ∀ A : Fin k → Set (NNReal × NNReal),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k,
              ladder (times i.succ) omega -
                ladder (times i.castSucc) omega ∈ A i} =
              ∏ i : Fin k,
                P {omega | ladder (times i.succ) omega -
                  ladder (times i.castSucc) omega ∈ A i}) := by
  sorry
