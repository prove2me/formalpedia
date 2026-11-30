-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.canonicalDelayedContactFormula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:42:09.251942+00:00
-- url     : https://prove2.me/submissions/82c01ebf-b6fd-4d79-b6d0-badf3a9924d3

import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_e3.hex_77.Thm_Kyprianou_Ch06_WorkerC_delayedAdaptedOpenLevelStopAndValue
import Theorems.hex_97.hex_12.Thm_Kyprianou_Ch06_WorkerC_delayedContactFromApproximateClocks
import Theorems.hex_d4.hex_fa.Thm_Kyprianou_Ch03_monotoneStoppingSupValuesLimitV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (a : NNReal) (D0 : Set NNReal) (hD0c : D0.Countable) (hD0d : Dense D0)
    (hD00 : (0 : NNReal) ∈ D0) :
    let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w})
    let g (t : NNReal) (z : NNReal → Real) : Real :=
      max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
    let W (n : Nat) (z : NNReal → Real) : WithTop NNReal := ⨅ q : ℚ≥0,
      if a ≤ (q : NNReal) ∧ -(1 / ((n : Real)+1)) < z (q : NNReal) - g (q : NNReal) z
      then ((q : NNReal) : WithTop NNReal) else ⊤
    let G : (NNReal → Real) → WithTop NNReal := fun z => ⨆ n, W n z
    Measurable G ∧
      (∀ᵐ w ∂P, G (fun t => X t w) = C w ∧
        (C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
          X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w)) := by
  classical
  dsimp only
  let U : NNReal → Omega → Real := fun t w => X t w - runningMaximum X t w
  obtain ⟨hM,hMr⟩ := Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous
    P (fun t => F t) X hX hF.1 hComplete hAdapted
  have hUr : ∀ᵐ w ∂P, ∀ t : NNReal, ContinuousWithinAt (fun u => U u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2,hMr] with w hw hm
    intro t
    exact (hw t).1.sub (hm t)
  have hUa (t : NNReal) : @Measurable Omega Real (F t) inferInstance (U t) :=
    (hAdapted t).sub (hM t)
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ -(1 / ((n : Real)+1)) < U t w})
  have hStop (n : Nat) : IsStopTime (fun t => F t) (T n) :=
    (Kyprianou.Ch06.WorkerC.delayedAdaptedOpenLevelStopAndValue P (fun t => F t)
      U hUr hF hComplete hUa a (-(1 / ((n : Real)+1)))).1
  have hV (n : Nat) : ∀ᵐ w ∂P, T n w ≠ ⊤ →
      -(1 / ((n : Real)+1)) ≤ U ((T n w).untopD 0) w := by
    filter_upwards [(Kyprianou.Ch06.WorkerC.delayedAdaptedOpenLevelStopAndValue
      P (fun t => F t) U hUr hF hComplete hUa a (-(1 / ((n : Real)+1)))).2] with w hw
    exact fun hf => (hw hf).2
  have hMono (w : Omega) : Monotone (fun n => T n w) := by
    intro n m hnm
    change sInf _ ≤ sInf _
    apply le_sInf
    rintro _ ⟨t,⟨ht,hx⟩,rfl⟩
    refine sInf_le ⟨t,⟨ht,?_⟩,rfl⟩
    have h := one_div_le_one_div_of_le (show 0 < (n : Real)+1 by positivity)
      (show (n : Real)+1 ≤ (m : Real)+1 by exact_mod_cast Nat.succ_le_succ hnm)
    linarith
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hy := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hlim := Kyprianou.Ch03.monotoneStoppingSupValuesLimitV1 P F Y hy hNatural T hStop hMono
  let S : Omega → WithTop NNReal := fun w => ⨆ n,T n w
  let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t | a ≤ t ∧ X t w = runningMaximum X t w})
  have hSC : ∀ᵐ w ∂P, S w = C w ∧
      (S w ≠ ⊤ → a ≤ (S w).untopD 0 ∧ X ((S w).untopD 0) w =
        runningMaximum X ((S w).untopD 0) w) := by
    filter_upwards [hlim,ae_all_iff.mpr hV,hX.2.1,hX.2.2.2.2] with w hl hv h0 hw
    have he (t : NNReal) : Y t w = X t w := by
      by_cases ht : t = 0 <;> simp [Y,ht,h0]
    have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hw u).1) (fun u => by
          rcases (hw u).2 with h | h
          · subst u; exact ⟨X 0 w,by simp⟩
          · exact h) t
      exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    apply Kyprianou.Ch06.WorkerC.delayedContactFromApproximateClocks X w a (fun n => T n w)
      (fun n => rfl) hb hv
    intro hf
    simpa only [he] using hl hf

  let g (t : NNReal) (z : NNReal → Real) : Real :=
    max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
  have hg (t : NNReal) : Measurable (g t) := by
    letI : Countable {u : NNReal // u ∈ D0 ∧ u ≤ t} :=
      (hD0c.mono (fun _ h => h.1)).to_subtype
    exact (Measurable.iSup (fun u : {u : NNReal // u ∈ D0 ∧ u ≤ t} =>
      measurable_pi_apply u.1)).max (measurable_pi_apply t)
  have hge : ∀ᵐ w ∂P, ∀ t, g t (fun r => X r w) = runningMaximum X t w := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro t
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun t => X t w) (fun t => (hw t).1) (fun t => by
        rcases (hw t).2 with h | h
        · subst t; exact ⟨X 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun u => X u w) '' Icc 0 t) :=
      ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    unfold runningMaximum
    rw [Set.image_eq_range]
    exact (AvramDividend.Classical.dense_timeSup_with_endpoint
      (fun u => X u w) (fun u => (hw u).1) D0 hD0d hD00 t
      (by simpa [Set.image_eq_range] using hBound)).symm
  let W (n : Nat) (z : NNReal → Real) : WithTop NNReal := ⨅ q : ℚ≥0,
    if a ≤ (q : NNReal) ∧ -(1 / ((n : Real)+1)) < z (q : NNReal) - g (q : NNReal) z
    then ((q : NNReal) : WithTop NNReal) else ⊤
  have hW (n : Nat) : Measurable (W n) := by
    apply Measurable.iInf
    intro q
    apply Measurable.ite
    · by_cases hq : a ≤ (q : NNReal)
      · simpa only [hq,true_and,Pi.sub_apply] using measurableSet_lt
          (measurable_const (a := -(1 / ((n : Real)+1))))
          ((measurable_pi_apply (q : NNReal)).sub (hg (q : NNReal)))
      · simp [hq]
    · exact measurable_const
    · exact measurable_const
  let G : (NNReal → Real) → WithTop NNReal := fun z => ⨆ n, W n z
  have hG : Measurable G := Measurable.iSup hW
  refine ⟨hG,?_⟩
  filter_upwards [hSC,hge,hUr] with w hsc hge hr
  have hWT (n : Nat) : W n (fun t => X t w) = T n w := by
    let K : Real := -(1 / ((n : Real)+1))
    change (⨅ q : ℚ≥0, if a ≤ (q : NNReal) ∧ K <
      X (q : NNReal) w - g (q : NNReal) (fun t => X t w)
      then ((q : NNReal) : WithTop NNReal) else ⊤) = T n w
    simp only [hge]
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨v,⟨hv,hx⟩,rfl⟩
      by_contra! hn
      obtain ⟨b,hvb,hb⟩ := exists_between hn
      have hbt : b ≠ ⊤ := ne_of_lt (hb.trans_le le_top)
      obtain ⟨r,hrb⟩ := WithTop.ne_top_iff_exists.mp hbt
      have hvr : v < r := WithTop.coe_lt_coe.mp (hvb.trans_eq hrb.symm)
      obtain ⟨q,hvq,hqr,hq⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun s => U s w - K) v r hvr (sub_pos.mpr hx)
          ((hr v).sub continuousWithinAt_const)
      have hle := iInf_le (fun q : ℚ≥0 =>
        if a ≤ (q : NNReal) ∧ K < X (q : NNReal) w - runningMaximum X (q : NNReal) w
        then ((q : NNReal) : WithTop NNReal) else ⊤) q
      rw [if_pos ⟨hv.trans hvq.le,sub_pos.mp hq⟩] at hle
      exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hqr).trans_eq hrb |>.trans hb)
    · apply le_iInf
      intro q
      split_ifs with hq
      · exact sInf_le ⟨(q : NNReal),hq,rfl⟩
      · exact le_top
  have he : G (fun t => X t w) = S w := by
    change (⨆ n, W n (fun t => X t w)) = ⨆ n,T n w
    simp only [hWT]
  refine ⟨he.trans hsc.1,?_⟩
  change C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
    X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w
  rw [← hsc.1]
  exact hsc.2
