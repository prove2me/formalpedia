-- Prove2me | solution 1 for markedClockStoppedEncodedLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:55:39.523537+00:00
-- url     : https://prove2.me/submissions/15b5ef0b-4d66-4bbe-bf77-9afba6ef510b

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_4d.hex_62.Thm_AvramDividend_Classical_piPathMeasure_eq_of_finite_cylinder_masses
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.Stopping
import Theorems.hex_cb.hex_65.Thm_Kyprianou_Ch03_strongMarkovFiniteStoppedEventMeasV1
import Theorems.hex_88.hex_95.Thm_Kyprianou_Ch03_strongMarkovCountableFibreFactorV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Theorems.hex_0c.hex_23.Thm_Kyprianou_Ch03_strongMarkovFiniteVectorLawLimitV1
import Theorems.hex_a4.hex_f3.Thm_AvramDividend_Classical_scaled_piPathMeasure_eq_of_finite_pushforwards
import Theorems.hex_6f.hex_f8.Thm_Kyprianou_Ch03_strongMarkovExtendedUpperGridV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Theorems.hex_55.hex_14.Thm_MeasureTheory_AnalyticSet_nullMeasurableSet
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.Floor
import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.NNReal.Basic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_93.hex_bd.Thm_markedClockEncodedDeterministicLaw
import Theorems.hex_b0.hex_a8.Thm_markedClockStoppedJointLawFromDeterministic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
-- The grid limit now imports the verified deterministic joint-law and countable-grid proofs.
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
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hFin : ∀ᵐ omega ∂P, ∀ t : NNReal, Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧ X s omega = runningMaximum X s omega})
    (Fext : NNReal → MeasurableSpace OmegaExt)
    (hExt : IsFiltration Fext ∧ IsRightContinuousFiltration Fext)
    (hNull : ∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (Fext t) B)
    (hBase : ∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B → @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B))
    (hJoint :
    (∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set Real)
      (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set OmegaExt),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet OmegaExt (Fext t) B →
      Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧
        (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ Nmono t (pi z) = j} *
        P {w | ∀ i : Fin k, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i}))) :
    let Y : NNReal → OmegaExt → (Sum NNReal Nat → ℝ) := fun t z =>
      Sum.elim (fun u => X (t+u) (pi z) - X t (pi z))
        (fun i => ((marks (Nmono t (pi z)+1+i) z : NNReal) : ℝ))
    let Y₀ : OmegaExt → (Sum NNReal Nat → ℝ) := fun z =>
      Sum.elim (fun u => X u (pi z)) (fun i => ((marks (1+i) z : NNReal) : ℝ))
    Measurable Y₀ ∧ ∀ T : OmegaExt → WithTop NNReal,
      IsStopTime Fext T →
      AEMeasurable (fun z => Y ((T z).untopD 0) z) (Q.restrict {z | T z ≠ ⊤}) ∧
      ∀ B : Set OmegaExt, @MeasurableSet OmegaExt (InformationAtStop Fext T) B →
        Measure.map (fun z => Y ((T z).untopD 0) z)
          (Q.restrict (B ∩ {z | T z ≠ ⊤})) =
        Q (B ∩ {z | T z ≠ ⊤}) • Measure.map Y₀ Q := by
  haveI := hQprob
  let G : Filtration NNReal mExt := ⟨Fext,hExt.1.1,hExt.1.2⟩
  let N : NNReal → OmegaExt → Nat := fun t z => Nmono t (pi z)
  have hN (s : NNReal) : Measurable (N s) := ((hNmeas s).mono (hF.1.2 s) le_rfl).comp hpi_meas
  let Y : NNReal → OmegaExt → (Sum NNReal Nat → ℝ) := fun t z =>
    Sum.elim (fun u => X (t+u) (pi z) - X t (pi z))
      (fun i => ((marks (N t z+1+i) z : NNReal) : ℝ))
  let Y₀ : OmegaExt → (Sum NNReal Nat → ℝ) := fun z =>
    Sum.elim (fun u => X u (pi z)) (fun i => ((marks (1+i) z : NNReal) : ℝ))
  have hDet := markedClockEncodedDeterministicLaw P Q pi hpi_meas hpi_map X hX.1
    marks hm_meas N hN lam hExp hIID hMarkPath Fext hExt.1.2 hJoint
  change (∀ s, Measurable (Y s)) ∧ Measurable Y₀ ∧ _ at hDet
  obtain ⟨hY,hY₀,hDet⟩ := hDet
  have hCad : ∀ᵐ z ∂Q, ∀ s, ContinuousWithinAt (fun t => X t (pi z)) (Set.Ici s) s := by
    have hh : ∀ᵐ w ∂(Measure.map pi Q), ∀ s, ContinuousWithinAt (fun t => X t w) (Set.Ici s) s := by
      rw [hpi_map]
      exact hX.2.2.2.2.mono fun w hw s => (hw s).1
    exact ae_of_ae_map hpi_meas.aemeasurable hh
  have hRight : ∀ᵐ z ∂Q, ∀ (s : NNReal) (i : Sum NNReal Nat),
      ContinuousWithinAt (fun t => Y t z i) (Set.Ici s) s := by
    filter_upwards [hCad] with z hz s i
    cases i with
    | inl u =>
      change ContinuousWithinAt (fun t => X (t+u) (pi z) - X t (pi z)) (Set.Ici s) s
      have hs : ContinuousWithinAt (fun t : NNReal => t + u) (Set.Ici s) s :=
        continuousWithinAt_id.add (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : NNReal => u) (Set.Ici s) s)
      have hlim : Tendsto (fun t : NNReal => t+u) (nhdsWithin s (Set.Ici s))
          (nhdsWithin (s+u) (Set.Ici (s+u))) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hs.tendsto, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        change s + u ≤ t + u
        exact add_le_add (show s ≤ t from ht) (le_refl u)
      exact ((hz (s+u)).tendsto.comp hlim).sub (hz s).tendsto
    | inr i =>
      change Tendsto (fun t => (marks (N t z+1+i) z : ℝ)) (nhdsWithin s (Set.Ici s))
        (nhds (marks (N s z+1+i) z : ℝ))
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [hNloc (pi z) s] with t ht
      exact congrArg (fun k => (marks (k+1+i) z : ℝ)) ht.symm
  refine ⟨hY₀, ?_⟩
  intro T hT
  let R : OmegaExt → NNReal := fun z => (T z).untopD 0
  have hfin (z : OmegaExt) (hz : T z ≠ ⊤) : T z = (R z : WithTop NNReal) := by
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hz
    rw [← hr]
    simp only [R, ← hr, WithTop.untopD_coe]
  obtain ⟨hStopMeas, hStopLaw⟩ := markedClockStoppedJointLawFromDeterministic
    G Q Y hY hRight (Measure.map Y₀ Q) hDet T hT R hfin
  refine ⟨hStopMeas, ?_⟩
  intro B hB
  exact hStopLaw B ((Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation Fext T hT B).mp hB)
