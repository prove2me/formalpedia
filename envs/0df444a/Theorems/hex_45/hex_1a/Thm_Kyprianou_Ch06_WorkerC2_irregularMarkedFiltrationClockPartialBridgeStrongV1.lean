-- Prove2me | Theorems.hex_45.hex_1a.Thm_Kyprianou_Ch06_WorkerC2_irregularMarkedFiltrationClockPartialBridgeStrongV1
-- name    : Kyprianou.Ch06.WorkerC2.irregularMarkedFiltrationClockPartialBridgeStrongV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T06:33:52.833136+00:00
-- url     : https://prove2.me/theorems/451aeb5b-432e-5126-9586-fed4f7c0f25b
-- title:
--   Partial filtration clock bridge without defective regeneration (filtration-corrected)
-- statement:
--   Filtration-corrected partial bridge for $82ace$: from combined count, base fields and $Exp$ marks, build $Fext,n,L$ satisfying the $10$ sound conjuncts (filtration, completeness, pullback, clock sum, count identity, masked revelation, suffix independence, future independence), omitting the defective $LocalTimeRegeneration$ admissibility conjunct which forces a $0$-$1$ law at $T_0=0$. Uses $Proved$ stratified filtration $efbfc$, suffix $0890$ and packaging $c02f$.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; partial correction of 82ace20b-c193-5fe7-8395-3ee57270ef55 omitting defective regeneration. Verified $F$-ignored $Info$ and $T_0$ collapse via read-only prints.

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

theorem Kyprianou.Ch06.WorkerC2.irregularMarkedFiltrationClockPartialBridgeStrongV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (hNae : ∀ᵐ w ∂P, ∀ t : NNReal, Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard)
    (hNloc : ∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w)
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (H : NNReal → Nat → MeasurableSpace OmegaExt)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hHmono : ∀ j, Monotone (fun t => H t j)) (hJmono : ∀ t, Monotone (H t))
    (hHle : ∀ t j, H t j ≤ mExt)
    (hHnull : ∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A)
    (hHN : ∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => Nmono t (pi z)))
    (hHM : ∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i))
    (hFin : ∀ᵐ omega ∂P, ∀ t : NNReal, Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧ X s omega = runningMaximum X s omega}) :
    ∃ (Fext : NNReal → MeasurableSpace OmegaExt) (n : NNReal → Omega → Nat) (L : NNReal → OmegaExt → NNReal),
      IsFiltration Fext ∧ IsRightContinuousFiltration Fext ∧
      (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (Fext t) B) ∧
      (∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B → @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B)) ∧
      (∀ t, @Measurable Omega Nat (F t) inferInstance (n t)) ∧
      (∀ᵐ z ∂Q, ∀ t : NNReal, L t z = ∑ i ∈ Finset.range (n t (pi z) + 1), marks i z) ∧
      (∀ᵐ omega ∂P, ∀ t : NNReal, n t omega = ({s : NNReal | 0 < s ∧ s ≤ t ∧ X s omega = runningMaximum X s omega}).ncard) ∧
      (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A → @MeasurableSet OmegaExt (Fext t) {z | i ≤ n t (pi z) ∧ marks i z ∈ A}) ∧
      (∀ (t : NNReal) (j k : Nat) (A : Fin k → Set NNReal) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ n t (pi z) = j ∧ (∀ i : Fin k, marks (j + 1 + i) z ∈ A i)} = Q {z | z ∈ B ∧ n t (pi z) = j} * ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
      (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i)} = Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) := by sorry
