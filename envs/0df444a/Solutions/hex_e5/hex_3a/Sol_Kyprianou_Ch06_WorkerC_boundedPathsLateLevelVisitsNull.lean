-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.boundedPathsLateLevelVisitsNull
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:54:51.344982+00:00
-- url     : https://prove2.me/submissions/89244667-00f9-40dd-bac9-0e53b141ed68

import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Process.Stopping
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (K l : Real) (u : NNReal) (hp : 0 < P {w | K-l < X u w})
    (T : Nat → Omega → WithTop NNReal)
    (hstop : ∀ n, IsStoppingTime F (T n))
    (hdelay : ∀ (n : Nat) (w : Omega), ((n : NNReal) : WithTop NNReal) ≤ T n w)
    (hvalue : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ → l ≤ X ((T n w).untopD 0) w) :
    P {w | (∀ t, X t w ≤ K) ∧ ∀ n, T n w ≠ ⊤} = 0 := by
  classical
  let C : Set Omega := {w | (∀ t, X t w ≤ K) ∧ ∀ n, T n w ≠ ⊤}
  let D (n : Nat) : Set Omega := ⋂ q : ℚ≥0, {w | (q : NNReal) ≤ n → X (q : NNReal) w ≤ K}
  let R (n : Nat) (w : Omega) := (T n w).untopD 0
  let p : ENNReal := P {w | K-l < X u w}
  let A (n : Nat) : Set Omega :=
    {w | w ∈ D n ∧ T n w ≠ ⊤ ∧ K-l < X (R n w+u) w-X (R n w) w}
  have hDm (n : Nat) : MeasurableSet[F (n : NNReal)] (D n) := by
    apply MeasurableSet.iInter
    intro q
    by_cases hq : (q : NNReal) ≤ n
    · simpa only [hq,true_implies] using
        (measurableSet_le ((hAdapted (q : NNReal)).mono (F.mono hq) le_rfl)
          measurable_const)
    · simp [hq]
  have hTm (n : Nat) : Measurable (T n) := by
    apply measurable_of_Iic
    intro t
    cases t using WithTop.recTopCoe with
    | top => simp
    | coe t => exact F.le t _ (hstop n t)
  have hRm (n : Nat) : Measurable (R n) := (WithTop.measurable_untopD 0).comp (hTm n)
  have hEval (g : Omega → NNReal) (hg : Measurable g) :
      Measurable (fun w => X (g w) w) :=
    (aemeasurable_iff_measurable (μ := P)).mp
      (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation P X hX.1
        (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1) g hg)
  have hAm (n : Nat) : MeasurableSet (A n) :=
    (F.le _ _ (hDm n)).inter ((measurableSet_eq_fun (hTm n) measurable_const).compl.inter
      (measurableSet_lt measurable_const
        ((hEval (fun w => R n w+u) ((hRm n).add measurable_const)).sub (hEval (R n) (hRm n)))))
  have hAlow (n : Nat) : P C * p ≤ P (A n) := by
    have hd (t : NNReal) : MeasurableSet[F t] (D n ∩ {w | T n w ≤ (t : WithTop NNReal)}) := by
      by_cases ht : (n : NNReal) ≤ t
      · exact (F.mono ht _ (hDm n)).inter (hstop n t)
      · have he : D n ∩ {w | T n w ≤ (t : WithTop NNReal)} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro w hw
          exact ht (WithTop.coe_le_coe.mp ((hdelay n w).trans hw.2))
        rw [he]
        exact @MeasurableSet.empty Omega (F t)
    have hfin (w : Omega) (hw : T n w ≠ ⊤) : T n w = (R n w : WithTop NNReal) := by
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hw
      rw [← hr]
      simp only [R,← hr,WithTop.untopD_coe]
    obtain ⟨hY,hLaw⟩ := Kyprianou.Ch06.WorkerC.generalStoppedLevyPathLaw
      P F X hX hIndependent (T n) (hstop n) (R n) hfin
    let B : Set (NNReal → Real) := {f | K-l < f u}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply u)
    have h := congrArg (fun M : Measure (NNReal → Real) => M B) (hLaw (D n) hd)
    have hY' := hY.mono_measure (Measure.restrict_mono (s := D n ∩ {w | T n w ≠ ⊤}) inter_subset_right le_rfl)
    rw [Measure.map_apply_of_aemeasurable hY' hB,Measure.smul_apply,
      Measure.map_apply (measurable_pi_lambda _ hX.1) hB] at h
    have hE : MeasurableSet ((fun w => fun v => X (R n w+v) w-X (R n w) w) ⁻¹' B) :=
      measurableSet_lt measurable_const
        ((hEval (fun w => R n w+u) ((hRm n).add measurable_const)).sub (hEval (R n) (hRm n)))
    rw [Measure.restrict_apply hE] at h
    have he : P (A n) = P (D n ∩ {w | T n w ≠ ⊤}) * p := by
      have hleft : (fun w => fun v => X (R n w+v) w-X (R n w) w) ⁻¹' B ∩ (D n ∩ {w | T n w ≠ ⊤}) = A n := by
        ext w
        simp [A,B,Set.mem_inter_iff]
        tauto
      rw [hleft] at h
      exact h
    rw [he]
    apply mul_le_mul' (measure_mono ?_) le_rfl
    intro w hw
    exact ⟨Set.mem_iInter.mpr (fun q _ => hw.1 _),hw.2 n⟩
  have hTail : ∀ᵐ w ∂P, ∃ n : Nat, ∀ m : Nat, n ≤ m → w ∉ A m := by
    filter_upwards [hvalue,hX.2.2.2.2] with w hv hr
    by_cases hex : ∃ t, K < X t w
    · obtain ⟨t,ht⟩ := hex
      obtain ⟨q,_,_,hq⟩ := AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun r => X r w-K) t (t+1) (by simp) (sub_pos.mpr ht)
        ((hr t).1.sub continuousWithinAt_const)
      obtain ⟨n,hn⟩ := exists_nat_gt (q : NNReal)
      refine ⟨n,fun m hm ha => ?_⟩
      have hle : (q : NNReal) ≤ m := hn.le.trans (by exact_mod_cast hm)
      exact (not_le_of_gt (sub_pos.mp hq)) (Set.mem_iInter.mp ha.1 q hle)
    · refine ⟨0,fun m _ ha => ?_⟩
      apply hex
      refine ⟨R m w+u,?_⟩
      have h := hv m ha.2.1
      have hi := ha.2.2
      linarith
  let G (n : Nat) : Set Omega := ⋃ m : Nat, ⋃ (_ : n ≤ m), A m
  have hGm (n : Nat) : MeasurableSet (G n) :=
    MeasurableSet.iUnion (fun m => MeasurableSet.iUnion (fun _ => hAm m))
  have hGa : Antitone G := by
    intro i j hij w hw
    simp only [G,Set.mem_iUnion] at hw ⊢
    obtain ⟨m,hm,ha⟩ := hw
    exact ⟨m,hij.trans hm,ha⟩
  have hGzero : P (⋂ n : Nat, G n) = 0 := by
    have he : ∀ᵐ w ∂P, w ∉ ⋂ n : Nat, G n := by
      filter_upwards [hTail] with w hw
      obtain ⟨n,hn⟩ := hw
      intro hi
      have hg := Set.mem_iInter.mp hi n
      simp only [G,Set.mem_iUnion] at hg
      obtain ⟨m,hm,ha⟩ := hg
      exact hn m hm ha
    rw [ae_iff] at he
    simpa only [not_not,Set.setOf_mem_eq] using he
  have hmeasure := hGa.measure_iInter (μ := P) (fun n => (hGm n).nullMeasurableSet)
    ⟨0,measure_ne_top P _⟩
  have hlow : P C * p ≤ ⨅ n : Nat, P (G n) := by
    apply le_iInf
    intro n
    refine (hAlow n).trans (measure_mono ?_)
    intro w hw
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨le_rfl,hw⟩⟩
  rw [← hmeasure,hGzero] at hlow
  by_contra hn
  exact (not_le_of_gt (ENNReal.mul_pos hn (ne_of_gt hp))) hlow
