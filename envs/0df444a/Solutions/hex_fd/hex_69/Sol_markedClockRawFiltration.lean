-- Prove2me | solution 1 for markedClockRawFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:26:07.023636+00:00
-- url     : https://prove2.me/submissions/ca0ba71a-1879-4cea-9e6e-9f5cc55e4210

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
    (F : NNReal → MeasurableSpace Omega)
    (hFil : IsFiltration F)
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hQcomp : Q.IsComplete) (hpi_meas : Measurable pi)
    (hm_meas : ∀ i, Measurable (marks i)) :
    ∃ G : NNReal → MeasurableSpace OmegaExt,
    IsFiltration G ∧
    (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (G t) B) ∧
    (∀ t, ((MeasurableSpace.comap pi (F t) ⊔
      ⨆ (i : Nat) (_ : i ≤ 0), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) ≤ G t) ∧
    (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A → @MeasurableSet OmegaExt (G t)
      {z | i ≤ Nmono t (pi z) ∧ marks i z ∈ A}) ∧
    (∀ (t : NNReal), @Measurable OmegaExt NNReal (G t) inferInstance
      (fun z => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z)) ∧
    (∀ (t : NNReal) (B : Set OmegaExt), @MeasurableSet OmegaExt (G t) B → ∀ j : Nat,
      @MeasurableSet OmegaExt
        ((MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
        MeasurableSpace.generateFrom {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N})
        (B ∩ {z | Nmono t (pi z) = j})) := by
  obtain ⟨hFmono, hFle⟩ := hFil
  haveI := hQcomp
  have hRaw_le : ∀ (t : NNReal) (j : Nat),
      (MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance)
        ≤ mExt := by
    intro t j
    apply sup_le
    · calc MeasurableSpace.comap pi (F t)
          ≤ MeasurableSpace.comap pi inferInstance :=
            MeasurableSpace.comap_mono (hFle t)
        _ ≤ mExt :=
            measurable_iff_comap_le.mp hpi_meas
    · apply iSup_le
      intro i
      apply iSup_le
      intro _
      exact measurable_iff_comap_le.mp (hm_meas i)
  have hZ_le : MeasurableSpace.generateFrom
      {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}
      ≤ mExt := by
    apply MeasurableSpace.generateFrom_le
    rintro A ⟨N, hN, hNP, hAN⟩
    have hQA : Q A = 0 := MeasureTheory.measure_mono_null hAN hNP
    exact (MeasureTheory.NullMeasurableSet.of_null hQA).measurable_of_complete
  have hH : ∀ (j : Nat), Monotone (fun t : NNReal =>
      (MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) := by
    intro j t1 t2 h
    apply sup_le_sup
    · apply sup_le_sup
      · exact MeasurableSpace.comap_mono (hFmono h)
      · exact le_rfl
    · exact le_rfl
  have hJ : ∀ (t : NNReal), Monotone (fun j : Nat =>
      (MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) := by
    intro t j1 j2 h
    apply sup_le_sup
    · apply sup_le_sup
      · exact le_rfl
      · apply iSup_le
        intro i
        apply iSup_le
        intro hi
        have hle : i ≤ j2 := Nat.le_trans hi h
        have h1 : MeasurableSpace.comap (marks i) inferInstance ≤
            (⨆ (_ : i ≤ j2), MeasurableSpace.comap (marks i) inferInstance) :=
          le_iSup (fun (_ : i ≤ j2) => MeasurableSpace.comap (marks i) inferInstance) hle
        have h2 : (⨆ (_ : i ≤ j2), MeasurableSpace.comap (marks i) inferInstance) ≤
            (⨆ (i' : Nat) (_ : i' ≤ j2), MeasurableSpace.comap (marks i') inferInstance) :=
          le_iSup (fun (i' : Nat) => ⨆ (_ : i' ≤ j2),
            MeasurableSpace.comap (marks i') inferInstance) i
        exact le_trans h1 h2
    · exact le_rfl
  have hHm : ∀ (t : NNReal) (j : Nat),
      (MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}
        ≤ mExt := by
    intro t j
    exact sup_le (hRaw_le t j) hZ_le
  have hNull : ∀ (t : NNReal) (j : Nat) (A : Set OmegaExt),
      Q A = 0 →
        @MeasurableSet OmegaExt
          ((MeasurableSpace.comap pi (F t) ⊔
            ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
          MeasurableSpace.generateFrom
            {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) A := by
    intro t j A hA
    obtain ⟨N, hAN, hN, hNP⟩ := exists_measurable_superset_of_null hA
    have hAZ : @MeasurableSet OmegaExt
        (MeasurableSpace.generateFrom
          {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) A :=
      MeasurableSpace.measurableSet_generateFrom ⟨N, hN, hNP, hAN⟩
    have hleZ : MeasurableSpace.generateFrom
          {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N} ≤
        ((MeasurableSpace.comap pi (F t) ⊔
          ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
        MeasurableSpace.generateFrom
          {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) :=
      le_sup_right
    exact hleZ _ hAZ
  have hNmeas_H : ∀ (t : NNReal) (j : Nat),
      @Measurable OmegaExt Nat
        ((MeasurableSpace.comap pi (F t) ⊔
          ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
        MeasurableSpace.generateFrom
          {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N})
        inferInstance
        (fun z => Nmono t (pi z)) := by
    intro t j
    have hbase : @Measurable Omega Nat (F t) inferInstance (Nmono t) := hNmeas t
    have hcomap : @Measurable OmegaExt Nat
        (MeasurableSpace.comap pi (F t)) inferInstance (fun z => Nmono t (pi z)) :=
      hbase.comp (comap_measurable pi)
    exact hcomap.mono (le_trans le_sup_left le_sup_left) le_rfl
  have hM_H : ∀ (t : NNReal) (j i : Nat), i ≤ j →
      @Measurable OmegaExt NNReal
        ((MeasurableSpace.comap pi (F t) ⊔
          ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
        MeasurableSpace.generateFrom
          {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N})
        inferInstance (marks i) := by
    intro t j i hij
    have hcell : @Measurable OmegaExt NNReal
        (MeasurableSpace.comap (marks i) inferInstance) inferInstance (marks i) :=
      comap_measurable _
    have hle1 : MeasurableSpace.comap (marks i) inferInstance ≤
        (MeasurableSpace.comap pi (F t) ⊔
          ⨆ (i' : Nat) (_ : i' ≤ j), MeasurableSpace.comap (marks i') inferInstance) := by
      apply le_trans _ le_sup_right
      have h1 : MeasurableSpace.comap (marks i) inferInstance ≤
          (⨆ (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) :=
        le_iSup (fun (_ : i ≤ j) => MeasurableSpace.comap (marks i) inferInstance) hij
      have h2 : (⨆ (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ≤
          (⨆ (i' : Nat) (_ : i' ≤ j), MeasurableSpace.comap (marks i') inferInstance) :=
        le_iSup (fun (i' : Nat) => ⨆ (_ : i' ≤ j),
          MeasurableSpace.comap (marks i') inferInstance) i
      exact le_trans h1 h2
    have hle : MeasurableSpace.comap (marks i) inferInstance ≤
        ((MeasurableSpace.comap pi (F t) ⊔
          ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
        MeasurableSpace.generateFrom
          {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) := by
      exact le_trans hle1 le_sup_left
    exact hcell.mono hle le_rfl
  obtain ⟨G, hGfil, hGnull, hGle0, hGmark, hGsum, hGslice⟩ :=
    Kyprianou.Ch06.WorkerC2.countStratifiedFiltration
      Q (fun t j => (MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N})
      (fun t z => Nmono t (pi z)) marks hH hJ hHm hNull hNmeas_H
      (fun w => hNmono (pi w)) hM_H
  exact ⟨G, hGfil, hGnull, hGle0, hGmark, hGsum, hGslice⟩
