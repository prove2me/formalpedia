-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markedClockProgressiveDeterministicJointLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:29:11.980153+00:00
-- url     : https://prove2.me/submissions/185d18f0-f40a-44d7-8fc0-f9cc7e936d72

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
import Theorems.hex_fd.hex_69.Thm_markedClockRawFiltration
import Theorems.hex_c3.hex_38.Thm_markedClockJointAtRawTime
import Theorems.hex_d3.hex_65.Thm_markedClockJointAtEnvelopeTime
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
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) :
    ∃ Fext : NNReal → MeasurableSpace OmegaExt,
    IsFiltration Fext ∧ IsRightContinuousFiltration Fext ∧
    (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (Fext t) B) ∧
    (∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B → @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B)) ∧
    (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A → @MeasurableSet OmegaExt (Fext t) {z | i ≤ Nmono t (pi z) ∧ marks i z ∈ A}) ∧
    (∀ (t : NNReal), @Measurable OmegaExt NNReal (Fext t) inferInstance
      (fun z => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z)) ∧
      (∀ (t : NNReal) (j k : Nat) (A : Fin k → Set NNReal) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧ (∀ i : Fin k, marks (j + 1 + i) z ∈ A i)} = Q {z | z ∈ B ∧ Nmono t (pi z) = j} * ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
      (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i)} = Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) ∧
    (∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set Real)
      (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set OmegaExt),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet OmegaExt (Fext t) B →
      Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧
        (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ Nmono t (pi z) = j} *
        P {w | ∀ i : Fin k, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i})) := by

  haveI := hQprob
  have hFle := hF.1.2
  obtain ⟨G, hGfil, hGnull, hGle0, hGmark, hGsum, hGslice⟩ :=
    markedClockRawFiltration F hF.1 Nmono hNmeas hNmono OmegaExt mExt Q pi marks hQcomp hpi_meas hm_meas
  -- Right-continuous envelope Fext from G (part16 pattern, explicit iInf).
  classical
  let Fext : NNReal → MeasurableSpace OmegaExt :=
    fun t => iInf (fun u : {u : NNReal // t < u} => G u.1)
  have hFext_mono : Monotone Fext := by
    intro t1 t2 hle
    show Fext t1 ≤ Fext t2
    simp only [Fext]
    apply le_iInf
    intro v
    have hv2 : t2 < v.1 := v.2
    have hv1 : t1 < v.1 := lt_of_le_of_lt hle hv2
    exact iInf_le (fun u : {u : NNReal // t1 < u} => G u.1) ⟨v.1, hv1⟩
  have hGleFext : ∀ t, G t ≤ Fext t := by
    intro t
    show G t ≤ Fext t
    simp only [Fext]
    apply le_iInf
    intro u
    have hle : t ≤ u.1 := le_of_lt u.2
    obtain ⟨hGmono, _⟩ := hGfil
    exact hGmono hle
  have hFext_le : ∀ t, Fext t ≤ mExt := by
    intro t
    have h01 : (0 : NNReal) < 1 := zero_lt_one
    have hu : t < t + 1 := lt_add_of_pos_right t h01
    have hle_inf : Fext t ≤ G (t + 1) := by
      simp only [Fext]
      exact iInf_le (fun u : {u : NNReal // t < u} => G u.1) ⟨t + 1, hu⟩
    obtain ⟨_, hGle⟩ := hGfil
    exact le_trans hle_inf (hGle _)
  have hFextFil : IsFiltration Fext := ⟨hFext_mono, hFext_le⟩
  have hGjoint := markedClockJointAtRawTime P F X hX hF hIndependentOfPast lam hl Nmono
    OmegaExt mExt Q pi marks hQprob hQcomp hpi_meas hpi_map hm_meas hExp hIID hMarkPath G hGslice
  have hJoint := markedClockJointAtEnvelopeTime P F X hX hF Nmono hNmeas hNloc
    OmegaExt mExt Q pi marks hQprob hQcomp hpi_meas hpi_map hm_meas G Fext (fun _ => rfl) hFext_le hGjoint
  refine ⟨Fext, hFextFil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJoint⟩
  · intro t
    show Fext t = iInf (fun v : {v : NNReal // t < v} => Fext v.1)
    simp only [Fext]
    apply le_antisymm
    · apply le_iInf
      intro v
      apply le_iInf
      intro w
      exact iInf_le (fun u : {u : NNReal // t < u} => G u.1) ⟨w.1, lt_trans v.2 w.2⟩
    · apply le_iInf
      intro u
      obtain ⟨v, htv, hvu⟩ := exists_between u.2
      exact le_trans
        (iInf_le (fun w : {w : NNReal // t < w} =>
          iInf (fun x : {x : NNReal // w.1 < x} => G x.1)) ⟨v, htv⟩)
        (iInf_le (fun x : {x : NNReal // v < x} => G x.1) ⟨u.1, hvu⟩)
  · intro t B hB
    exact (hGleFext t) _ (hGnull t _ hB)
  · intro t B hB
    have hc : @MeasurableSet OmegaExt (MeasurableSpace.comap pi (F t)) (pi ⁻¹' B) :=
      hB.preimage (comap_measurable pi)
    apply (hGleFext t) _
    apply hGle0 t _
    exact (le_trans le_sup_left le_sup_left : MeasurableSpace.comap pi (F t) ≤ _) _ hc
  · intro t i A hA
    exact (hGleFext t) _ (hGmark t i A hA)
  · intro t
    exact (hGsum t).mono (hGleFext t) le_rfl
  · intro t j k A B hA hB
    have h := hJoint t j 0 k (Fin.elim0) (Fin.elim0) A B (fun i => Fin.elim0 i) hA hB
    simpa only [Fin.forall_fin_zero, true_and, Set.ofPred_true, measure_univ, mul_one] using h
  · intro t k times obs B hobs hB
    let D : Nat → Set OmegaExt := fun j => {z | z ∈ B ∧ Nmono t (pi z) = j}
    let R : Set OmegaExt := {z | ∀ i : Fin k, X (t+times i) (pi z) - X t (pi z) ∈ obs i}
    let E : Nat → Set OmegaExt := fun j => D j ∩ R
    let c : ENNReal := P {w | ∀ i : Fin k, X (times i) w ∈ obs i}
    have hN : @Measurable OmegaExt Nat mExt inferInstance (fun z => Nmono t (pi z)) :=
      ((hNmeas t).mono (hFle t) le_rfl).comp hpi_meas
    have hD (j : Nat) : @MeasurableSet OmegaExt mExt (D j) :=
      ((hFext_le t) _ hB).inter (hN (measurableSet_singleton j))
    have hR : @MeasurableSet OmegaExt mExt R := by
      have he : R = ⋂ i : Fin k,
          (fun z => X (t+times i) (pi z) - X t (pi z)) ⁻¹' obs i := by
        ext z
        simp [R]
      rw [he]
      exact @MeasurableSet.iInter _ _ _ _ _ fun i =>
        (((hX.1 _).sub (hX.1 _)).comp hpi_meas) (hobs i)
    have hE (j : Nat) : @MeasurableSet OmegaExt mExt (E j) := (hD j).inter hR
    have hDisD : Pairwise (Function.onFun Disjoint D) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro z hi hj
      exact hij (hi.2.symm.trans hj.2)
    have hDisE : Pairwise (Function.onFun Disjoint E) := by
      intro i j hij
      exact (hDisD hij).mono Set.inter_subset_left Set.inter_subset_left
    have hUD : (⋃ j, D j) = B := by
      ext z
      simp only [Set.mem_iUnion, D, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    have hUE : (⋃ j, E j) =
        {z | z ∈ B ∧ ∀ i : Fin k, X (t+times i) (pi z) - X t (pi z) ∈ obs i} := by
      ext z
      simp only [Set.mem_iUnion, E, D, R, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨h, _⟩, hr⟩ => ⟨h, hr⟩, fun ⟨h, hr⟩ => ⟨_, ⟨h, rfl⟩, hr⟩⟩
    have hj (j : Nat) : Q (E j) = Q (D j) * c := by
      have he : E j = {z | z ∈ B ∧ Nmono t (pi z) = j ∧
          (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i)} := by
        ext z
        simp only [E, D, R, Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto
      rw [he]
      have hh := hJoint t j k 0 obs times (Fin.elim0) B hobs (fun i => Fin.elim0 i) hB
      simpa only [Fin.forall_fin_zero, and_true, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one, D, c] using hh
    rw [← hUE, ← hUD, measure_iUnion hDisE hE, measure_iUnion hDisD hD]
    simp only [hj]
    exact ENNReal.tsum_mul_right
