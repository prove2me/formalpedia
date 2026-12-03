-- Prove2me | solution 1 for markedClockJointAtEnvelopeTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:29:26.387149+00:00
-- url     : https://prove2.me/submissions/27987e2d-464d-44a4-ba55-472b9c9133f9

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
import Theorems.hex_d6.hex_59.Thm_markedClockJointEnvelopeLimit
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
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNloc : ∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w)
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (G Fext : NNReal → MeasurableSpace OmegaExt)
    (hFext_def : ∀ t, Fext t = iInf (fun u : {u : NNReal // t < u} => G u.1))
    (hFext_le : ∀ t, Fext t ≤ mExt)
    (hGjoint :
      ∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set Real)
        (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set OmegaExt),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet OmegaExt (G t) B →
      Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧
        (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ Nmono t (pi z) = j} *
        P {w | ∀ i : Fin k, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i})) :
      ∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set Real)
        (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set OmegaExt),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet OmegaExt (Fext t) B →
      Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧
        (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ Nmono t (pi z) = j} *
        P {w | ∀ i : Fin k, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i}) := by
  have markedClockSeqFromRight (t : NNReal) :
      ∃ u : Nat → NNReal, (∀ n, t < u n) ∧ Tendsto u atTop (nhds t) := by
    classical
    let u : Nat → NNReal := fun n => t + ((1 : NNReal) / (((n + 1 : Nat) : NNReal)))
    have hpos : ∀ n, (0 : NNReal) < (1 : NNReal) / (((n + 1 : Nat) : NNReal)) := by
      intro n
      apply div_pos zero_lt_one
      have h1 : (0 : NNReal) < (((n + 1 : Nat) : NNReal)) := by
        have hnat : (0 : Nat) < n + 1 := Nat.succ_pos n
        exact_mod_cast hnat
      exact h1
    refine ⟨u, ?_, ?_⟩
    · intro n
      show t < t + _
      exact lt_add_of_pos_right t (hpos n)
    · have hlim : Tendsto (fun n : Nat => (1 : NNReal) / ((((n + 1 : Nat) : NNReal)))) atTop (nhds 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hadd : Tendsto (fun n : Nat => t + (1 : NNReal) / ((((n + 1 : Nat) : NNReal)))) atTop (nhds (t + 0)) :=
        tendsto_const_nhds.add hlim
      simpa [u] using hadd
  haveI := hQprob
  have hFle := hF.1.2
  intro t j k m obs times A B hobs hA hB
  obtain ⟨u, hu, hlim⟩ := markedClockSeqFromRight t
  have hu_mem : ∀ᶠ n in atTop, u n ∈ Set.Ici t :=
    Filter.Eventually.of_forall fun n => le_of_lt (hu n)
  have hw : Tendsto u atTop (nhdsWithin t (Set.Ici t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim hu_mem
  let D : NNReal → Set OmegaExt := fun s => {z | z ∈ B ∧ Nmono s (pi z) = j}
  let W : Set OmegaExt := {z | ∀ i : Fin m, marks (j+1+i) z ∈ A i}
  let Y : Omega → (Fin k → Real) := fun w i => X (times i) w
  let V : NNReal → OmegaExt → (Fin k → Real) :=
    fun s z i => X (s+times i) (pi z) - X s (pi z)
  have hD (s : NNReal) : @MeasurableSet OmegaExt mExt (D s) := by
    have hNm : Measurable (fun z => Nmono s (pi z)) :=
      ((hNmeas s).mono (hFle s) le_rfl).comp hpi_meas
    exact ((hFext_le t) _ hB).inter (hNm (measurableSet_singleton j))
  have hW' : @MeasurableSet OmegaExt mExt W := by
    have heq : W = ⋂ i : Fin m, (marks (j+1+i)) ⁻¹' A i := by
      ext z
      simp [W]
    rw [heq]
    exact @MeasurableSet.iInter _ _ _ _ _ fun i => (hm_meas _) (hA i)
  have hY : Measurable Y := measurable_pi_lambda _ fun i => hX.1 _
  have hV (s : NNReal) : @Measurable OmegaExt (Fin k → Real) mExt inferInstance (V s) :=
    measurable_pi_lambda _ fun i => ((hX.1 _).sub (hX.1 _)).comp hpi_meas
  have hs : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∈ D (u n) ↔ z ∈ D t := by
    filter_upwards with z
    filter_upwards [hw.eventually (hNloc (pi z) t)] with n hn
    simp only [D, Set.mem_ofPred_eq, hn]
  have hCadQ : ∀ᵐ z ∂Q, ∀ a : NNReal, ContinuousWithinAt (fun b => X b (pi z)) (Set.Ici a) a := by
    have h : ∀ᵐ w ∂(Measure.map pi Q), ∀ a : NNReal,
        ContinuousWithinAt (fun b => X b w) (Set.Ici a) a := by
      rw [hpi_map]
      exact hX.2.2.2.2.mono fun w hw' a => (hw' a).1
    exact ae_of_ae_map hpi_meas.aemeasurable h
  have hconv : ∀ᵐ z ∂Q, Tendsto (fun n => V (u n) z) atTop (nhds (V t z)) := by
    filter_upwards [hCadQ] with z hz
    apply tendsto_pi_nhds.mpr
    intro i
    have hshift : Tendsto (fun n => u n + times i) atTop (nhdsWithin (t+times i) (Set.Ici (t+times i))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (hlim.add tendsto_const_nhds)
      · exact Filter.Eventually.of_forall fun n => add_le_add (le_of_lt (hu n)) le_rfl
    exact ((hz (t+times i)).tendsto.comp hshift).sub ((hz t).tendsto.comp hw)
  let c : ENNReal := ∏ i : Fin m, Q {z | marks i z ∈ A i}
  have hc : c ≠ ⊤ := ENNReal.prod_ne_top fun i _ => measure_ne_top Q _
  have hdet (n : Nat) (C : Fin k → Set Real) (hC : ∀ i, MeasurableSet (C i)) :
      Q {z | z ∈ D (u n) ∧ (∀ i, V (u n) z i ∈ C i) ∧ z ∈ W} =
        Q (D (u n)) * P {w | ∀ i, Y w i ∈ C i} * c := by
    have hBB : @MeasurableSet OmegaExt
        (iInf (fun v : {v : NNReal // t < v} => G v.1)) B := hFext_def t ▸ hB
    have hBG : @MeasurableSet OmegaExt (G (u n)) B :=
      (iInf_le (fun v : {v : NNReal // t < v} => G v.1) ⟨u n, hu n⟩) _ hBB
    have heq : {z : OmegaExt | z ∈ D (u n) ∧ (∀ i, V (u n) z i ∈ C i) ∧ z ∈ W} =
      {z : OmegaExt | z ∈ B ∧ Nmono (u n) (pi z) = j ∧
        (∀ i, X (u n + times i) (pi z) - X (u n) (pi z) ∈ C i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} := by
      ext z
      simp only [D, V, W, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact hGjoint (u n) j k m C times A B hC hA hBG
  have hh := markedClockJointEnvelopeLimit Q P k Y hY (fun n => V (u n)) (V t)
    (fun n => hV (u n)) (hV t) hconv (fun n => D (u n)) (D t) W
    (fun n => hD (u n)) (hD t) hW' hs c hc hdet obs hobs
  have heq : {z : OmegaExt | z ∈ D t ∧ (∀ i, V t z i ∈ obs i) ∧ z ∈ W} =
    {z : OmegaExt | z ∈ B ∧ Nmono t (pi z) = j ∧
      (∀ i, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
      (∀ i : Fin m, marks (j+1+i) z ∈ A i)} := by
    ext z
    simp only [D, V, W, Set.mem_ofPred_eq]
    tauto
  rw [heq] at hh
  exact hh
