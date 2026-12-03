-- Prove2me | solution 1 for markedClockJointAtRawTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:30:02.794379+00:00
-- url     : https://prove2.me/submissions/b1a08250-24d4-4ce7-9815-c3c071e7a0e4

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_ef.hex_bf.Thm_Kyprianou_Ch06_WorkerC2_countStratifiedFiltration
import Theorems.hex_6b.hex_75.Thm_markedClockCompletedPrefixJointLaw
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (G : NNReal → MeasurableSpace OmegaExt)
    (hGslice :
    (∀ (t : NNReal) (B : Set OmegaExt), @MeasurableSet OmegaExt (G t) B → ∀ j : Nat,
      @MeasurableSet OmegaExt
        ((MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
        MeasurableSpace.generateFrom {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N})
        (B ∩ {z | Nmono t (pi z) = j}))) :
      ∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set Real)
        (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set OmegaExt),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet OmegaExt (G t) B →
      Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧
        (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ Nmono t (pi z) = j} *
        P {w | ∀ i : Fin k, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i}) := by
  haveI := hQprob
  have hFle := hF.1.2
  intro t j k m obs times A B hobs hA hB
  let U : Set Omega := {w | ∀ i : Fin k, X (t+times i) w - X t w ∈ obs i}
  let c : ENNReal := P {w | ∀ i : Fin k, X (times i) w ∈ obs i}
  let S : Set OmegaExt := {z | z ∈ B ∧ Nmono t (pi z) = j}
  have hUm : MeasurableSet U := by
    have heq : U = ⋂ i : Fin k, (fun w => X (t+times i) w - X t w) ⁻¹' obs i := by
      ext w
      simp [U]
    rw [heq]
    exact MeasurableSet.iInter fun i => ((hX.1 _).sub (hX.1 _)) (hobs i)
  have hind : ∀ D, @MeasurableSet Omega (F t) D → P (D ∩ U) = P D * c := by
    intro D hD
    exact hIndependentOfPast t k times obs D hobs hD
  have hSeq : S = B ∩ {z : OmegaExt | Nmono t (pi z) = j} := by
    ext z
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hS := hSeq.symm ▸ hGslice t B hB j
  have he := markedClockCompletedPrefixJointLaw P Q pi hpi_map F marks hm_meas lam hExp
    hIID hMarkPath hQcomp hpi_meas hFle t j m A hA U hUm c (measure_ne_top _ _) hind _ rfl S hS
  have heq : {z : OmegaExt | z ∈ S ∧ pi z ∈ U ∧
      (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
    {z : OmegaExt | z ∈ B ∧ Nmono t (pi z) = j ∧
      (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
      (∀ i : Fin m, marks (j+1+i) z ∈ A i)} := by
    ext z
    simp only [S, U, Set.mem_ofPred_eq]
    tauto
  rw [heq] at he
  simpa only [S, c, mul_assoc] using he
