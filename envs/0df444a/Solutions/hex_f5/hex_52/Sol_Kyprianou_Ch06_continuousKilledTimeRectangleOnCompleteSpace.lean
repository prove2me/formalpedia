-- Prove2me | solution 1 for Kyprianou.Ch06.continuousKilledTimeRectangleOnCompleteSpace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:34:12.571281+00:00
-- url     : https://prove2.me/submissions/0ee6825f-1b6a-454e-af65-4694de77eb08

import Theorems.hex_e5.hex_19.Thm_Kyprianou_Ch06_continuousClockNaturalFiltrationAndPathFunctional
import Theorems.hex_f0.hex_a5.Thm_Kyprianou_Ch06_rationalCoordinateInverseFunctional
import Theorems.hex_9f.hex_21.Thm_Kyprianou_Ch06_shiftedClockRationalPathFunctional
import Theorems.hex_7e.hex_7b.Thm_Kyprianou_Ch06_rationalInverseStoppingTimeModification
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_60.hex_ee.Thm_Kyprianou_Ch05_levyStoppedTimeStateMeasurableV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Continuous-clock killed inverse rectangles on a complete probability space. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∀ (s t : NNReal) (A : Set (NNReal × ℝ)) (B : Set NNReal),
      MeasurableSet A → MeasurableSet B →
      P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧
        (((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A ∧
        (inverseLocalTime L (s+t) w).untopD 0 -
          (inverseLocalTime L s w).untopD 0 ∈ B)} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        ((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A} *
      P {w | inverseLocalTime L t w ≠ ⊤ ∧
        (inverseLocalTime L t w).untopD 0 ∈ B} := by
  classical
  intro s t A B hA hB
  let Y : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  let T (r : NNReal) (w : Omega) := inverseLocalTime L r w
  let R (r : NNReal) (w : Omega) := (T r w).untopD 0
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  obtain ⟨G,hG,hGR,hComplete,hAdapt,hLA,hFun⟩ :=
    continuousClockNaturalFiltrationAndPathFunctional P F X L hX hL hc
  have hp : ∀ᵐ w ∂P, ∀ r, ContinuousWithinAt (fun u => L u w) (Ici r) r :=
    hc.mono fun _ hw _ => hw.1.continuousAt.continuousWithinAt
  obtain ⟨U,hU,hUT⟩ := rationalInverseStoppingTimeModification P F L hL.1 hL.2.1
    hL.2.2.1 hp s
  obtain ⟨V,hV,hVT⟩ := rationalInverseStoppingTimeModification P (fun t => G t) L
    ⟨fun _ _ h => G.mono h,G.le⟩ hGR hLA hp s
  have hVs : IsStoppingTime G V := hV
  have hpath : ∀ᵐ w ∂P,
      (∀ r, T r w ≠ ⊤ → T r w = (R r w:WithTop NNReal)) ∧
      (∀ r, T r w ≠ ⊤ → L (R r w) w = r) ∧
      (∀ r, T r w ≠ ⊤ → X (R r w) w = runningMaximum X (R r w) w) ∧
      Monotone (fun r => L r w) ∧ Continuous (fun r => L r w) ∧ L 0 w = 0 ∧
      (∀ r, X r w = Y r w) := by
    filter_upwards [hc,hL.2.2.2.1,hX.2.2.2.2,hX.2.1] with w hcw hl hx hz
    have hR (r : NNReal) (hr : T r w ≠ ⊤) : T r w = (R r w : WithTop NNReal) := by
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hr
      change T r w = (↑((T r w).untopD 0) : WithTop NNReal)
      rw [← hu,WithTop.untopD_coe]
    have hb (r : NNReal) : BddAbove ((fun u : NNReal => X u w) '' Icc 0 r) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with h | h
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact h) r
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hlevel (r : NNReal) (hr : T r w ≠ ⊤) : L (R r w) w = r :=
      (WorkerC.continuousInverseRestart L w hl.2.1 hcw.1 hcw.2 r
        (R r w) (hR r hr)).1
    have hcontact (r : NNReal) (hr : T r w ≠ ⊤) :
        X (R r w) w = runningMaximum X (R r w) w :=
      WorkerC.continuousInverseContact X L w (fun u => (hx u).1)
        hb hl.2.1 hl.2.2 r (R r w) (hR r hr) (hlevel r hr)
    refine ⟨hR,hlevel,hcontact,hl.2.1,hcw.1,hcw.2,?_⟩
    intro r
    by_cases hr : r=0 <;> simp [Y,hr,hz]
  have hbad : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hpath,hUT] with w hw hu
    apply propext
    change (U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w) ↔ False
    rw [show U w = T s w from hu]
    exact iff_false_intro (fun h => h.2 (hw.2.2.1 s h.1))
  choose f hf hfEq using fun q : ℚ≥0 => hFun (q:NNReal)
  obtain ⟨H,hH,hHval⟩ := rationalCoordinateInverseFunctional f hf t
  have hshift := shiftedClockRationalPathFunctional P F X L hL.2.2.2.2.2.1
    (hc.mono fun _ hw => hw.2) U hU hbad f hf hfEq
  let W : Omega → NNReal → ℝ := fun w u =>
    Y ((V w).untopD 0+u) w-Y ((V w).untopD 0) w
  let Q : Omega → NNReal → ℝ := fun w u => Y u w
  have hOrig : ∀ᵐ w ∂P, H (Q w) = T t w := by
    filter_upwards [hpath,ae_all_iff.mpr hfEq] with w hw he
    have heq : Q w = fun u => X u w := funext fun u => (hw.2.2.2.2.2.2 u).symm
    rw [heq]
    have hh := hHval (fun r (_ : NNReal → ℝ) => L r w) (fun u => X u w)
      (fun r => hw.2.2.2.2.1.continuousAt.continuousWithinAt)
      (fun q => (he q).symm)
    exact hh
  have hShift : ∀ᵐ w ∂P, T s w ≠ ⊤ →
      (H (W w) ≠ ⊤ ↔ T (s+t) w ≠ ⊤) ∧
      (T (s+t) w ≠ ⊤ → (H (W w)).untopD 0 = R (s+t) w-R s w) := by
    filter_upwards [hpath,hUT,hVT,hshift] with w hw hu hv hs
    intro ht
    obtain ⟨hR,hlevel,hcontact,hm,hcont,hzero,hXY⟩ := hw
    change U w = T s w at hu
    change V w = T s w at hv
    let u := R s w
    have hUfin : U w ≠ ⊤ := hu ▸ ht
    have hweq : W w = fun q => X (u+q) w-X u w := by
      funext q
      unfold W
      rw [hv,← hXY,← hXY]
    let K : NNReal → Omega → NNReal := fun r w' => L (u+r) w' - s
    have hcoord (q : ℚ≥0) : f q (W w) = K (q:NNReal) w := by
      have he := hs hUfin q
      rw [hu] at he
      change L (u+(q:NNReal)) w-L u w =
        f q (fun z => X (u+z) w-X u w) at he
      rw [hlevel s ht,← hweq] at he
      exact he.symm
    have hK : Continuous (fun r => K r w) := by
      unfold K
      have he : (fun r => L (u+r) w - s) =
          (fun r => ((L (u+r) w:ℝ)-(s:ℝ)).toNNReal) := by
        funext r
        by_cases h : s ≤ L (u+r) w
        · rw [← NNReal.coe_sub h,Real.toNNReal_coe]
        · rw [tsub_eq_zero_of_le (le_of_not_ge h),Real.toNNReal_of_nonpos]
          exact sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_not_ge h))
      rw [he]
      exact continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp
        (hcont.comp (continuous_const.add continuous_id))).sub continuous_const)
    have hH' := hHval (fun r (_ : NNReal → ℝ) => K r w) (W w)
      (fun r => hK.continuousAt.continuousWithinAt) hcoord
    have hH'' : H (W w) = inverseLocalTime K t w := hH'
    have hFin (J : NNReal → Omega → NNReal) (r : NNReal) :
        inverseLocalTime J r w ≠ ⊤ ↔ ∃ v : NNReal, r < J v w := by
      rw [← (WorkerC.inverseClockSurvivalAndMonotonicity J w).2 r]
      constructor
      · intro h
        by_contra! hn
        exact (not_le_of_gt h) (sSup_le (by
          rintro _ ⟨v,_,rfl⟩
          exact WithTop.coe_le_coe.mpr (hn v)))
      · rintro ⟨v,hv'⟩
        exact (WithTop.coe_lt_coe.mpr hv').trans_le (le_sSup ⟨v,mem_univ _,rfl⟩)
    have hsurv : inverseLocalTime K t w ≠ ⊤ ↔ T (s+t) w ≠ ⊤ := by
      change inverseLocalTime K t w ≠ ⊤ ↔ inverseLocalTime L (s+t) w ≠ ⊤
      rw [hFin,hFin]
      constructor
      · rintro ⟨r,hr⟩
        exact ⟨u+r,by simpa [K,add_comm] using (lt_tsub_iff_right.mp hr)⟩
      · rintro ⟨r,hr⟩
        exact ⟨r,lt_tsub_iff_right.mpr (by
          have hle : L r w ≤ L (u+r) w := hm le_add_self
          simpa [add_comm] using hr.trans_le hle)⟩
    rw [hH'']
    refine ⟨hsurv,?_⟩
    intro hst
    obtain ⟨_,hi⟩ := (WorkerC.continuousInverseRestart L w hm hcont hzero
      s u (hR s ht)).2 t (R (s+t) w) (hR (s+t) hst)
    rw [show inverseLocalTime K t w = ((R (s+t) w-u:NNReal):WithTop NNReal) from hi,
      WithTop.untopD_coe]
  let D : Set Omega := {w | ((V w).untopD 0,if V w = ⊤ then 0 else Y ((V w).untopD 0) w) ∈ A}
  let E : Set (NNReal → ℝ) := {z | H z ≠ ⊤ ∧ (H z).untopD 0 ∈ B}
  have hE : MeasurableSet E := (hH (measurableSet_singleton ⊤)).compl.inter
    (((WithTop.measurable_untopD 0).comp hH) hB)
  have hD : @MeasurableSet Omega hVs.measurableSpace D :=
    (Kyprianou.Ch05.levyStoppedTimeStateMeasurableV1 P G Y hY hG V hVs) hA
  have hDcut : ∀ r, @MeasurableSet Omega (G r) (D ∩ {w | V w ≤ (r:WithTop NNReal)}) :=
    ((hVs.measurableSet D).mp hD).2
  have hDm : MeasurableSet D := hVs.measurableSpace_le _ hD
  have hVm : Measurable V := hVs.measurable.mono hVs.measurableSpace_le le_rfl
  have hS : MeasurableSet {w | V w ≠ ⊤} := (hVm (measurableSet_singleton ⊤)).compl
  have hVfinite (w : Omega) (hw : V w ≠ ⊤) :
      V w = (((V w).untopD 0:NNReal):WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hw
    rw [← hu,WithTop.untopD_coe]
  obtain ⟨hW,hLaw⟩ := Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1
    P G Y hY hG (Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P G Y hY hG)
    V hVs (fun w => (V w).untopD 0) hVfinite
  have hQ : Measurable Q := by
    apply measurable_pi_lambda
    intro r
    by_cases hr : r = 0
    · simp [Q,Y,hr]
    · simpa [Q,Y,hr] using hX.1 r
  let S := {w | V w ≠ ⊤}
  have hWr : AEMeasurable W (P.restrict (D ∩ S)) :=
    hW.mono_measure (Measure.restrict_mono (inter_subset_right : D ∩ S ⊆ S) le_rfl)
  have he := congrArg (fun M : Measure (NNReal → ℝ) => M E) (hLaw D hDcut)
  change (Measure.map W (P.restrict (D ∩ S))) E =
    (P (D ∩ S) • Measure.map Q P) E at he
  rw [Measure.map_apply_of_aemeasurable hWr hE,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hQ hE,Measure.restrict_apply₀ (hWr.nullMeasurable hE)] at he
  have hleft : (W ⁻¹' E ∩ (D ∩ S) : Set Omega) =ᵐ[P]
      {w | T (s+t) w ≠ ⊤ ∧ ((R s w,runningMaximum X (R s w) w) ∈ A ∧
        R (s+t) w-R s w ∈ B)} := by
    filter_upwards [hpath,hVT,hShift] with w hw hv hs
    apply propext
    change V w = T s w at hv
    change ((H (W w) ≠ ⊤ ∧ (H (W w)).untopD 0 ∈ B) ∧
      (((V w).untopD 0,if V w = ⊤ then 0 else Y ((V w).untopD 0) w) ∈ A ∧ V w ≠ ⊤)) ↔ _
    rw [hv]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      have hst := (hs h4).1.mp h1
      rw [if_neg h4,← hw.2.2.2.2.2.2,hw.2.2.1 s h4] at h3
      rw [(hs h4).2 hst] at h2
      exact ⟨hst,h3,h2⟩
    · rintro ⟨hst,hA',hB'⟩
      have h4 : T s w ≠ ⊤ := by
        intro hh
        exact hst (top_unique (hh ▸ (WorkerC.inverseClockSurvivalAndMonotonicity L w).1 le_self_add))
      refine ⟨⟨(hs h4).1.mpr hst,?_⟩,?_,h4⟩
      · rw [(hs h4).2 hst]
        exact hB'
      · rw [if_neg h4,← hw.2.2.2.2.2.2,hw.2.2.1 s h4]
        exact hA'
  have hright : (D ∩ S : Set Omega) =ᵐ[P]
      {w | T s w ≠ ⊤ ∧ (R s w,runningMaximum X (R s w) w) ∈ A} := by
    filter_upwards [hpath,hVT] with w hw hv
    apply propext
    change V w = T s w at hv
    change (((V w).untopD 0,if V w = ⊤ then 0 else Y ((V w).untopD 0) w) ∈ A ∧ V w ≠ ⊤) ↔ _
    rw [hv]
    constructor
    · rintro ⟨ha,ht⟩
      rw [if_neg ht,← hw.2.2.2.2.2.2,hw.2.2.1 s ht] at ha
      exact ⟨ht,ha⟩
    · rintro ⟨ht,ha⟩
      refine ⟨?_,ht⟩
      rw [if_neg ht,← hw.2.2.2.2.2.2,hw.2.2.1 s ht]
      exact ha
  have hfresh : (Q ⁻¹' E : Set Omega) =ᵐ[P] {w | T t w ≠ ⊤ ∧ R t w ∈ B} := by
    filter_upwards [hOrig] with w hw
    apply propext
    change (H (Q w) ≠ ⊤ ∧ (H (Q w)).untopD 0 ∈ B) ↔ _
    rw [hw]
    rfl
  rw [measure_congr hleft,measure_congr hright,measure_congr hfresh] at he
  exact he
