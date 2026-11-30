-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.delayedAdaptedOpenLevelStopAndValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:58:23.991842+00:00
-- url     : https://prove2.me/submissions/adc42ded-6794-43f1-8083-16724833271a

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hRight : ∀ᵐ w ∂P, ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (a : NNReal) (K : Real) :
    let T : Omega → WithTop NNReal := fun w =>
      sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | a ≤ v ∧ K < X v w})
    IsStopTime F T ∧
      (∀ᵐ w ∂P, T w ≠ ⊤ → a ≤ (T w).untopD 0 ∧ K ≤ X ((T w).untopD 0) w) := by
  classical
  dsimp only
  let T : Omega → WithTop NNReal := fun w =>
    sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | a ≤ v ∧ K < X v w})
  have hlt (r : NNReal) (w : Omega) :
      T w < (r : WithTop NNReal) ↔
        ∃ v : NNReal, a ≤ v ∧ v < r ∧ K < X v w := by
    constructor
    · intro h
      by_contra! hn
      have hl : (r : WithTop NNReal) ≤ T w := by
        unfold T
        apply le_sInf
        rintro _ ⟨v,⟨hv,hx⟩,rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! hvr
        exact (not_lt_of_ge (hn v hv hvr)) hx
      exact (not_le_of_gt h) hl
    · rintro ⟨v,hv,hvr,hx⟩
      have hl : T w ≤ (v : WithTop NNReal) :=
        sInf_le ⟨v,⟨hv,hx⟩,rfl⟩
      exact hl.trans_lt (WithTop.coe_lt_coe.mpr hvr)
  have htransfer (u : NNReal) (E D : Set Omega)
      (hD : @MeasurableSet Omega (F u) D) (he : E =ᵐ[P] D) :
      @MeasurableSet Omega (F u) E := by
    have h1 : P (E \ D) = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [he] with w hw
      apply propext
      change (w ∈ E ∧ w ∉ D) ↔ False
      change (w ∈ E) = (w ∈ D) at hw
      rw [hw]
      simp
    have h2 : P (D \ E) = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [he] with w hw
      apply propext
      change (w ∈ D ∧ w ∉ E) ↔ False
      change (w ∈ E) = (w ∈ D) at hw
      rw [hw]
      simp
    have hE : E = (D \ (D \ E)) ∪ (E \ D) := by
      ext w
      simp only [mem_diff,mem_union]
      tauto
    rw [hE]
    exact (hD.diff (hComplete u _ h2)).union (hComplete u _ h1)
  have hltmeas (r u : NNReal) (hru : r ≤ u) :
      @MeasurableSet Omega (F u) {w | T w < (r : WithTop NNReal)} := by
    let D : Set Omega := ⋃ q : ℚ≥0,
      {w | a ≤ (q : NNReal) ∧ (q : NNReal) < r ∧ K < X (q : NNReal) w}
    have hD : @MeasurableSet Omega (F u) D := by
      apply MeasurableSet.iUnion
      intro q
      by_cases hq : a ≤ (q : NNReal) ∧ (q : NNReal) < r
      · simp only [hq.1,hq.2,true_and]
        exact measurableSet_lt measurable_const
          ((hAdapted (q : NNReal)).mono (hF.1.1 (hq.2.le.trans hru)) le_rfl)
      · have he : {w : Omega | a ≤ (q : NNReal) ∧
              (q : NNReal) < r ∧ K < X (q : NNReal) w} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
          exact fun h => hq ⟨h.1,h.2.1⟩
        rw [he]
        exact @MeasurableSet.empty Omega (F u)
    apply htransfer u _ D hD
    filter_upwards [hRight] with w hw
    apply propext
    change T w < (r : WithTop NNReal) ↔ w ∈ D
    rw [hlt]
    constructor
    · rintro ⟨v,hv,hvr,hx⟩
      obtain ⟨q,hvq,hqr,hqX⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun s => X s w - K) v r hvr (sub_pos.mpr hx)
          ((hw v).sub continuousWithinAt_const)
      exact Set.mem_iUnion.mpr ⟨q,hv.trans hvq.le,hqr,sub_pos.mp hqX⟩
    · intro h
      obtain ⟨q,hq,hqr,hx⟩ := Set.mem_iUnion.mp h
      exact ⟨(q : NNReal),hq,hqr,hx⟩
  have hstop  : IsStopTime F T := by
    intro t
    rw [hF.2 t]
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro u
    have he : {w | T w ≤ (t : WithTop NNReal)} =
        ⋂ q : ℚ≥0, {w | t < (q : NNReal) → (q : NNReal) < u.1 →
          T w < ((q : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro hw q htq hqu
        exact hw.trans_lt (WithTop.coe_lt_coe.mpr htq)
      · intro hw
        by_contra! hn
        have hu : (t : WithTop NNReal) < (u.1 : WithTop NNReal) :=
          WithTop.coe_lt_coe.mpr u.2
        obtain ⟨v,hv,hvlt⟩ := exists_between (lt_min hn hu)
        have hvtop : v ≠ ⊤ := ne_of_lt (hvlt.trans_le le_top)
        obtain ⟨r,rfl⟩ := WithTop.ne_top_iff_exists.mp hvtop
        obtain ⟨q,htq,hqr,_⟩ :=
          AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
            (fun _ : NNReal => (1 : Real)) t r (WithTop.coe_lt_coe.mp hv)
            zero_lt_one continuousWithinAt_const
        have hqu : (q : NNReal) < u.1 :=
          hqr.trans (WithTop.coe_lt_coe.mp (lt_min_iff.mp hvlt).2)
        exact (not_lt_of_gt ((WithTop.coe_lt_coe.mpr hqr).trans
          (lt_min_iff.mp hvlt).1)) (hw q htq hqu)
    rw [he]
    apply MeasurableSet.iInter
    intro q
    by_cases hq : t < (q : NNReal) ∧ (q : NNReal) < u.1
    · simp only [hq.1,hq.2,true_implies]
      exact hltmeas (q : NNReal) u.1 hq.2.le
    · have he : {w : Omega | t < (q : NNReal) → (q : NNReal) < u.1 →
          T w < ((q : NNReal) : WithTop NNReal)} = univ := by
        ext w
        simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
        exact fun h1 h2 => (hq ⟨h1,h2⟩).elim
      rw [he]
      exact @MeasurableSet.univ Omega (F u.1)
  refine ⟨hstop,?_⟩
  filter_upwards [hRight] with w hw
  intro hfin
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hT : T w = (u : WithTop NNReal) := hu.symm
  change a ≤ (T w).untopD 0 ∧ K ≤ X ((T w).untopD 0) w
  rw [hT,WithTop.untopD_coe]
  have ha : (a : WithTop NNReal) ≤ T w := by
    apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact WithTop.coe_le_coe.mpr hv.1
  rw [hT] at ha
  refine ⟨WithTop.coe_le_coe.mp ha,?_⟩
  by_contra! hn
  have hN := (hw u).preimage_mem_nhdsWithin (Iio_mem_nhds hn)
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
  obtain ⟨b,hub,hb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨u+1,by simp⟩
  have hlt' : T w < (b : WithTop NNReal) := by rw [hT]; exact WithTop.coe_lt_coe.mpr hub
  obtain ⟨v,hav,hvb,hvX⟩ := (hlt b w).mp hlt'
  have huv : u ≤ v := by
    have hle : T w ≤ (v : WithTop NNReal) := sInf_le ⟨v,⟨hav,hvX⟩,rfl⟩
    rw [hT] at hle
    exact WithTop.coe_le_coe.mp hle
  exact (not_lt_of_ge (show X v w ≤ K from (hsub ⟨hb ⟨huv,hvb⟩,huv⟩).le)) hvX
