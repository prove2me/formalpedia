-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.rawObservationApproximationOfPositiveContactTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:34:42.442027+00:00
-- url     : https://prove2.me/submissions/074bbaf5-fdd9-4d4f-8bfb-592563bd247b

import Theorems.hex_c5.hex_9d.Thm_Kyprianou_Ch06_WorkerC_rawFiltrationContactObservationGrid
import Theorems.hex_41.hex_9c.Thm_Kyprianou_Ch06_WorkerC_countableContactStopApproximation
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Positive contact occupation immediately after a target time supplies
decreasing genuine raw-filtration contact stops, provided the strict
past-cut events have adapted versions. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (mu : Measure NNReal) [SFinite mu] [NullSingletonClass mu]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (T : Omega → WithTop NNReal)
    (K A : NNReal → Set Omega)
    (hK : ∀ t, @MeasurableSet Omega (F t) (K t))
    (hA : ∀ t, @MeasurableSet Omega (F t) (A t))
    (hKE : ∀ t, ∀ᵐ w ∂P, w ∈ K t ↔ T w < (t : WithTop NNReal))
    (hPos : ∀ᵐ w ∂P, ∀ a : NNReal, T w < (a : WithTop NNReal) →
      0 < mu (MaximumContactTimes X w ∩ Ioo ((T w).untopD 0) a)) :
    ∃ R : Nat → Omega → WithTop NNReal,
      (∀ n, IsStopTime F (R n)) ∧
      (∀ w, Antitone (fun n => R n w)) ∧
      (∀ n, P {w | R n w ≠ ⊤ ∧ X ((R n w).untopD 0) w ≠
        runningMaximum X ((R n w).untopD 0) w} = 0) ∧
      (∀ n, @MeasurableSet Omega (InformationAtStop F (R n))
        {w | R n w ≠ ⊤ ∧ w ∈ A ((R n w).untopD 0)}) ∧
      ∀ᵐ w ∂P, (∀ n, R n w ≠ ⊤ → T w < R n w) ∧
        (∀ n, T w ≤ R n w) ∧ Tendsto (fun n => R n w) atTop (nhds (T w)) := by
  classical
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S' := insert 0 S
  letI : Countable S' := (hSc.insert 0).to_subtype
  letI : Nonempty S' := ⟨⟨0,mem_insert _ _⟩⟩
  have hSd' : Dense S' := hSd.mono (subset_insert _ _)
  obtain ⟨j,hj⟩ := exists_surjective_nat (S' × S')
  let J (n : Nat) : Set NNReal := Ioo (j n).1.val (j n).2.val
  obtain ⟨C,D,_,hDc,hC,hGrid⟩ :=
    Kyprianou.Ch06.WorkerC.rawFiltrationContactObservationGrid
      P mu F X L hX hL J (fun n => measurableSet_Ioo)
  letI : Countable D := hDc.to_subtype
  have hKall : ∀ᵐ w ∂P, ∀ t : D, w ∈ K t.val ↔ T w < (t.val : WithTop NNReal) :=
    ae_all_iff.mpr (fun t => hKE t.val)
  let E (t : NNReal) : Set Omega := {w | (t,w) ∈ C} ∩ K t
  have hE (t : NNReal) : @MeasurableSet Omega (F t) (E t) := (hC t).inter (hK t)
  have hApprox : ∀ᵐ w ∂P,
      (∀ t ∈ D, w ∈ E t → T w ≤ (t : WithTop NNReal)) ∧
      (∀ a : NNReal, T w < (a : WithTop NNReal) → ∃ t ∈ D, t < a ∧ w ∈ E t) := by
    filter_upwards [hGrid,hKall,hPos] with w hw hk hp
    refine ⟨fun t ht he => ((hk ⟨t,ht⟩).mp he.2).le,?_⟩
    intro a ha
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
    have hba : b < a := WithTop.coe_lt_coe.mp (hb ▸ ha)
    have hpos := hp a ha
    rw [← hb,WithTop.untopD_coe] at hpos
    let H := MaximumContactTimes X w
    let U (n : Nat) : Set NNReal :=
      if b ≤ (j n).1.val ∧ (j n).2.val ≤ a then H ∩ J n else ∅
    have hcover : H ∩ Ioo b a ⊆ ⋃ n, U n := by
      intro t ht
      obtain ⟨p,hpS,hp⟩ := hSd'.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ht.2.1)
      obtain ⟨q,hqS,hq⟩ := hSd'.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ht.2.2)
      obtain ⟨n,hn⟩ := hj (⟨p,hpS⟩,⟨q,hqS⟩)
      apply mem_iUnion.mpr
      refine ⟨n,?_⟩
      simp only [U,J,hn,hp.1.le,hq.2.le,and_self,if_true]
      exact ⟨ht.1,hp.2,hq.1⟩
    have hSome : ∃ n, 0 < mu (U n) := by
      by_contra! hn
      have hz : mu (⋃ n, U n) = 0 := measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (hn n))
      exact (not_lt_of_ge (by rw [← hz]; exact measure_mono hcover)) hpos
    obtain ⟨n,hn⟩ := hSome
    by_cases hh : b ≤ (j n).1.val ∧ (j n).2.val ≤ a
    · have hn' : 0 < mu (H ∩ J n) := by simpa [U,hh] using hn
      obtain ⟨t,ht,htJ,htC⟩ := hw.2 n hn'
      have hbt : b < t := hh.1.trans_lt htJ.1
      have hTt : T w < (t : WithTop NNReal) := by rw [← hb]; exact WithTop.coe_lt_coe.mpr hbt
      exact ⟨t,ht,htJ.2.trans_le hh.2,htC,(hk ⟨t,ht⟩).mpr hTt⟩
    · simp [U,hh] at hn
  obtain ⟨R,hR,hAnti,hAtt,hStop,hLim⟩ :=
    Kyprianou.Ch06.WorkerC.countableContactStopApproximation
      P F hL.1 D hDc E A hE hA T hApprox
  refine ⟨R,hR,hAnti,?_,hStop,?_⟩
  · intro n
    have hh : ∀ᵐ w ∂P, ¬ (R n w ≠ ⊤ ∧ X ((R n w).untopD 0) w ≠
        runningMaximum X ((R n w).untopD 0) w) := by
      filter_upwards [hGrid] with w hw
      intro h
      obtain ⟨t,ht,he,he'⟩ := hAtt n w h.1
      have hc := (hw.1 t ht).mp he'.1
      apply h.2
      rw [he,WithTop.untopD_coe]
      exact hc
    simpa only [not_not,Set.setOf_mem_eq] using (ae_iff.mp hh)
  · filter_upwards [hKall,hLim] with w hk hl
    refine ⟨?_,hl⟩
    intro n hn
    obtain ⟨t,ht,he,he'⟩ := hAtt n w hn
    rw [he]
    exact (hk ⟨t,ht⟩).mp he'.2
