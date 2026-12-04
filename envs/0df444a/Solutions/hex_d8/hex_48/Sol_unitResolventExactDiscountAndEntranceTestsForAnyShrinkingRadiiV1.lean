-- Prove2me | solution 1 for unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:56:35.507756+00:00
-- url     : https://prove2.me/submissions/99490334-8f67-49d7-a70e-c62c05edcd3d

import Theorems.hex_61.hex_55.Thm_expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
import Theorems.hex_79.hex_d5.Thm_levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
import Theorems.hex_09.hex_2e.Thm_strongMarkovJointFiniteTimeAndFuturePathLawV1
import Theorems.hex_ad.hex_04.Thm_translatedClosedHittingTimeHasJointMeasurableVersionV1
import Theorems.hex_67.hex_81.Thm_unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1
import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (r : ℕ → ℝ) (hr₀ : ∀ n, 0 < r n) (hrA : Antitone r) (hrL : Tendsto r atTop (𝓝 0))
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1) :
    ∃ (h : ℝ → ℝ≥0∞) (G : ℕ → ℝ → ℝ≥0∞), Measurable h ∧
      (∀ x, h x = ∫⁻ w, ⨆ t : Ioi (0:NNReal),
        if X t w = x then ENNReal.ofReal (Real.exp (-((t:NNReal):ℝ))) else 0 ∂P) ∧
      (∀ x, h x ≤ 1) ∧
      (∀ x, (0 < h x) ↔ (0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})) ∧
      (∀ n, Measurable (G n)) ∧ (∀ n x, G n x ≤ 1) ∧
      (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (h x))) ∧
      (∀ r : ℝ, 0 < r → ∀ x : ℝ,
        h x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r))) ∧
      (∀ n, ∀ᵐ x ∂volume,
        M (Icc (x-r n) (x+r n)) ≤ G n x * M (Icc (-(2*r n)) (2*r n))) := by
  have separateFiniteTimeAndFutureWeightsFactorOfJointProductLawV1
      {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
      (Q : Measure Ω) [IsFiniteMeasure Q] (W : Measure B) [IsFiniteMeasure W]
      (T : Ω → A) (Z : Ω → B)
      (hT : AEMeasurable T Q) (hZ : AEMeasurable Z Q)
      (hLaw : Q.map (fun w => (T w,Z w)) = (Q.map T).prod W)
      (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ w, f (T w) * g (Z w) ∂Q) = (∫⁻ w, f (T w) ∂Q) * (∫⁻ z, g z ∂W) := by
    let k (p : A × B) := f p.1 * g p.2
    have hk : Measurable k := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    calc
      _ = ∫⁻ p, k p ∂Q.map (fun w => (T w,Z w)) :=
        (lintegral_map' hk.aemeasurable (hT.prodMk hZ)).symm
      _ = ∫⁻ p, k p ∂(Q.map T).prod W := by rw [hLaw]
      _ = (∫⁻ t, f t ∂Q.map T) * (∫⁻ z, g z ∂W) :=
        lintegral_prod_mul hf.aemeasurable hg.aemeasurable
      _ = _ := by rw [lintegral_map' hf.aemeasurable hT]

  have extendedNonnegativeRateOneDiscountContinuousV1 :
      Continuous (fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal) : ℝ)))) := by
    classical
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    let g (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
    have hg : Continuous g := by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
    have hk (s : WithTop NNReal) (hs : s ≠ ⊤) : k s = g (s.untopD 0) := if_neg hs
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto k (𝓝 t) (𝓝 (k t))
    by_cases ht : t = ⊤
    · subst t
      rw [show k ⊤ = 0 from if_pos rfl]
      apply tendsto_order.mpr
      constructor
      · intro y hy
        exact (not_lt_zero hy).elim
      · intro y hy
        have hReal : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
          change Tendsto (ENNReal.ofReal ∘ fun x : ℝ => Real.exp (-x)) atTop (𝓝 0)
          simpa only [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
        obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp hReal).2 y hy)
        let c : NNReal := b.toNNReal
        filter_upwards [((WithTop.tendsto_nhds_top_iff (fun z : WithTop NNReal => z)).mp
          (tendsto_id (x := 𝓝 (⊤ : WithTop NNReal)))) c] with s hs
        by_cases htop : s = ⊤
        · simpa only [k,if_pos htop] using hy
        · rw [hk _ htop]
          obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
          have hc : c < u := WithTop.coe_lt_coe.mp (hu ▸ hs)
          have hcu : (c:ℝ) < (u:ℝ) := hc
          rw [← hu,WithTop.untopD_coe]
          exact hb _ ((Real.le_coe_toNNReal b).trans hcu.le)
    · rw [hk _ ht]
      have he : ∀ᶠ s in 𝓝 t, s ∈ ({⊤} : Set (WithTop NNReal))ᶜ :=
        isClosed_singleton.isOpen_compl.mem_nhds (by exact ht)
      have hl : Tendsto (g ∘ WithTop.untopD (0:NNReal)) (𝓝 t) (𝓝 (g (t.untopD 0))) :=
        (hg.tendsto (t.untopD 0)).comp (WithTop.tendsto_untopD (0:NNReal) ht)
      exact hl.congr' (he.mono (fun s hs => (hk _ hs).symm))

  have extendedFirstPointHittingDiscountEqualsSupremumOfPositiveContactDiscountsV1
      {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (z : ℝ) :
      let t := Kyprianou.Ch03.firstHittingTime X {z} w
      (if t = ⊤ then (0:ℝ≥0∞) else ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))) =
        ⨆ u : Ioi (0:NNReal), if X u w = z then
          ENNReal.ofReal (Real.exp (-((u:NNReal):ℝ))) else 0 := by
    classical
    let S := {t : NNReal | 0 < t ∧ X t w = z}
    let g (t : NNReal) := ENNReal.ofReal (Real.exp (-(t:ℝ)))
    let V := ⨆ u : Ioi (0:NNReal), if X u w = z then g u else 0
    let A := Kyprianou.Ch03.firstHittingTime X {z} w
    have hA : A = sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) := rfl
    change (if A = ⊤ then 0 else g (A.untopD 0)) = V
    by_cases hS : S.Nonempty
    · have hb : BddBelow S := ⟨0,fun _ _ => zero_le⟩
      rw [hA,← WithTop.coe_sInf' hS hb,if_neg WithTop.coe_ne_top,WithTop.untopD_coe]
      apply le_antisymm
      · have hG : Continuous g :=
          ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
        change g (sInf S) ∈ Iic V
        rw [← (isClosed_Iic : IsClosed (Iic V)).closure_eq]
        apply (hG.continuousWithinAt (s := S)).mem_closure (csInf_mem_closure hS hb)
        intro u hu
        change g u ≤ V
        have h' : (if X u w = z then g u else 0) ≤ V :=
          iSup_le_iff.mp (show V ≤ V from le_rfl) ⟨u,hu.1⟩
        simpa only [if_pos hu.2] using h'
      · apply iSup_le
        intro u
        by_cases hu : X u w = z
        · rw [if_pos hu]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          apply neg_le_neg
          exact_mod_cast (csInf_le hb (show (u:NNReal) ∈ S from ⟨u.property,hu⟩))
        · rw [if_neg hu]
          exact bot_le
    · have hE : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      rw [hA,hE,image_empty,sInf_empty,if_pos rfl]
      apply le_antisymm bot_le
      apply iSup_le
      intro u
      by_cases hu : X u w = z
      · exact (hS ⟨u,⟨u.property,hu⟩⟩).elim
      · rw [if_neg hu]
        exact le_rfl
  classical
  let τ (C : Set ℝ) := Kyprianou.Ch03.firstHittingTime X C
  let S (C : Set ℝ) (w : Ω) : NNReal := (τ C w).untopD 0
  let A (C : Set ℝ) := {w | τ C w ≠ ⊤}
  let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
    ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
  have hk : Continuous k := extendedNonnegativeRateOneDiscountContinuousV1
  let d (C : Set ℝ) := ∫⁻ w, k (τ C w) ∂P
  have hk1 (t : WithTop NNReal) : k t ≤ 1 := by
    by_cases ht : t = ⊤
    · simp [k,ht]
    · simpa only [k, if_neg ht, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg (t.untopD 0))))
  let B (x a : ℝ) := Icc (x-a) (x+a)
  let h (x : ℝ) := d {x}
  let G (n : ℕ) (x : ℝ) := if x = 0 then h x else d (B x (r n))
  have hsT (C : Set ℝ) (w : Ω) (hw : τ C w ≠ ⊤) : τ C w = (S C w : WithTop NNReal) := by
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [S,← hs,WithTop.untopD_coe]
  have hsE (C : Set ℝ) (w : Ω) (hw : Kyprianou.Ch03.firstEntranceTime X C w ≠ ⊤) :
      Kyprianou.Ch03.firstEntranceTime X C w =
        (((Kyprianou.Ch03.firstEntranceTime X C w).untopD 0 : NNReal):WithTop NNReal) := by
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [← hs,WithTop.untopD_coe]
  have hStop (C : Set ℝ) (hC : IsClosed C) : IsStoppingTime F (τ C) :=
    Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isClosed P F X hX hF C hC
      (fun w => (Kyprianou.Ch03.firstEntranceTime X C w).untopD 0) (S C)
      (fun w hw => hsE C w (bne_iff_ne.mp hw)) (fun w hw => hsT C w (bne_iff_ne.mp hw))
  have hA (C : Set ℝ) (hC : IsClosed C) : MeasurableSet (A C) :=
    (hStop C hC).measurableSet_eq_top.compl
  have hS (C : Set ℝ) (hC : IsClosed C) : Measurable (S C) := (hStop C hC).measurable'.untopD _
  have hR (C : Set ℝ) (hC : IsClosed C) (D L K : Set ℝ)
      (hD : MeasurableSet D) (hL : MeasurableSet L) (hK : MeasurableSet K)
      (hLo : ∀ᵐ w ∂P.restrict (A C), ∀ u,
        X (S C w+u) w-X (S C w) w ∈ L → X (S C w+u) w ∈ K)
      (hHi : ∀ᵐ w ∂P.restrict (A C), ∀ u,
        X (S C w+u) w ∈ K → X (S C w+u) w-X (S C w) w ∈ D) :
      d C * M L ≤ M K ∧
        ((∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ K → w ∈ A C ∧ S C w ≤ t) →
          M K ≤ d C * M D) := by
    obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let Z (w : Ω) (u : NNReal) := X (S C w+u) w-X (S C w) w
    let Y (w : Ω) (t : NNReal) := X t w
    have hmY : Measurable Y := measurable_pi_lambda _ hm
    let W (w : Ω) (u : NNReal) := E (Y w,S C w+u) - E (Y w,S C w)
    have hmW : Measurable W := by
      apply measurable_pi_lambda
      intro u
      exact (hE.comp (hmY.prodMk ((hS C hC).add measurable_const))).sub
        (hE.comp (hmY.prodMk (hS C hC)))
    have hZ : AEMeasurable Z (P.restrict (A C)) := by
      refine hmW.aemeasurable.congr ?_
      filter_upwards [ae_restrict_of_ae hr] with w hw
      funext u
      change E (Y w,S C w+u) - E (Y w,S C w) = Z w u
      rw [hEval (Y w) hw,hEval (Y w) hw]
    have hLaw := strongMarkovJointFiniteTimeAndFuturePathLawV1 P F X hX hF (τ C) (hStop C hC)
      (S C) (hS C hC) (hsT C) hZ hmY
    have hCeq : d C = ∫⁻ w, ENNReal.ofReal (Real.exp (-((S C w:NNReal):ℝ))) ∂P.restrict (A C) := by
      rw [← lintegral_indicator (hA C hC)]
      apply lintegral_congr
      intro w
      by_cases ht : τ C w = ⊤
      · rw [indicator_of_notMem (show w ∉ A C from fun h => h ht)]
        exact if_pos ht
      · rw [indicator_of_mem (show w ∈ A C from ht)]
        exact if_neg ht
    rw [hCeq]
    exact unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1 P X hm hr M hM
      (S C) (hS C hC) (A C) (hA C hC) hLaw K D L hK hD hL hLo hHi
  have hJ (K : Set ℝ) (hK : IsClosed K) :
      Measurable (fun x : ℝ => d {y | y-x ∈ K}) := by
    obtain ⟨T,hT,hEq⟩ := translatedClosedHittingTimeHasJointMeasurableVersionV1
      P F X hX hm hF hFC hr K hK
    have hTm : Measurable (fun x => ∫⁻ w, k (T (x,w)) ∂P) := Measurable.lintegral_prod_right
      (show Measurable (Function.uncurry (fun x w => k (T (x,w)))) from hk.measurable.comp hT)
    have he : (fun x => ∫⁻ w, k (T (x,w)) ∂P) = fun x => d {y | y-x ∈ K} := by
      funext x
      exact lintegral_congr_ae ((hEq x).fun_comp k)
    rwa [he] at hTm
  have hP0 (x : ℝ) : {y : ℝ | y-x ∈ ({0} : Set ℝ)} = {x} := by
    apply Set.ext
    intro y
    change y-x = 0 ↔ y = x
    exact sub_eq_zero
  have hPi (x a : ℝ) : {y : ℝ | y-x ∈ Icc (-a) a} = B x a := by
    apply Set.ext
    intro y
    change -a ≤ y-x ∧ y-x ≤ a ↔ x-a ≤ y ∧ y ≤ x+a
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
  have hhm : Measurable h := by simpa only [hP0,h] using hJ {0} isClosed_singleton
  refine ⟨h,G,hhm,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    change (∫⁻ w, k (τ {x} w) ∂P) = _
    exact lintegral_congr (fun w => extendedFirstPointHittingDiscountEqualsSupremumOfPositiveContactDiscountsV1 X w x)
  · intro x
    exact (lintegral_mono (fun w => hk1 (τ {x} w))).trans_eq (by simp)
  · intro x
    have hmτ : Measurable (τ {x}) := (hStop {x} isClosed_singleton).measurable'
    have hk' (t : WithTop NNReal) : k t ≠ 0 ↔ t ≠ ⊤ := by
      by_cases ht : t = ⊤
      · simp [k,ht]
      · simp [k,ht,Real.exp_pos]
    have hhc : Function.support (fun w => k (τ {x} w)) =
        {w | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
      apply Set.ext
      intro w
      change k (τ {x} w) ≠ 0 ↔ _
      rw [hk',← lt_top_iff_ne_top]
      unfold τ Kyprianou.Ch03.firstHittingTime
      rw [sInf_lt_iff]
      constructor
      · rintro ⟨u,⟨t,ht,rfl⟩,_⟩
        exact ⟨t,ht.1,mem_singleton_iff.mp ht.2⟩
      · rintro ⟨t,ht,hEq⟩
        exact ⟨(t:WithTop NNReal),⟨t,⟨ht,mem_singleton_iff.mpr hEq⟩,rfl⟩,WithTop.coe_lt_top _⟩
    change 0 < (∫⁻ w, k (τ {x} w) ∂P) ↔ _
    have hkt : Measurable (fun w => k (τ {x} w)) := hk.measurable.comp hmτ
    rw [lintegral_pos_iff_support hkt,hhc]
  · intro n
    have hG : Measurable (fun x => d (B x (r n))) := by
      simpa only [hPi] using hJ (Icc (-(r n)) (r n)) isClosed_Icc
    exact Measurable.ite (measurableSet_singleton 0) hhm hG
  · intro n x
    have h' (C : Set ℝ) : d C ≤ 1 :=
      (lintegral_mono (fun w => hk1 (τ C w))).trans_eq (by simp)
    dsimp [G,h]
    split <;> exact h' _
  · intro x
    by_cases hx : x = 0
    · simpa only [G,if_pos hx] using tendsto_const_nhds
    · have hL := levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1 P F X hX hF
        h0 hr x hx r (fun n => (hr₀ n).le) hrA hrL (fun n => hStop _ isClosed_Icc)
      simpa only [G,if_neg hx,h,d,k,τ,B] using expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
        P (fun n => τ (B x (r n))) (τ {x}) (fun n => (hStop _ isClosed_Icc).measurable') hL
  · intro a ha x
    have hlo : ∀ᵐ w ∂P.restrict (A {x}), ∀ u,
        X (S {x} w+u) w-X (S {x} w) w ∈ Icc (-a) a → X (S {x} w+u) w ∈ B x a := by
      filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem (hA {x} isClosed_singleton)] with w hw wa u hu
      have hcontact := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
        X w {x} isClosed_singleton hw).2 _ (hsT _ w wa)
      have he := mem_singleton_iff.mp hcontact
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact (hR {x} isClosed_singleton univ (Icc (-a) a) (B x a)
      MeasurableSet.univ measurableSet_Icc measurableSet_Icc hlo (Eventually.of_forall (fun _ _ _ => trivial))).1
  · intro n
    have hA0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      have he : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
      rw [he]
      exact measure_singleton (μ := volume) (0:ℝ)
    filter_upwards [hA0] with x hx
    dsimp [G]
    rw [if_neg hx]
    let C := B x (r n)
    have hhi : ∀ᵐ w ∂P.restrict (A C), ∀ u,
        X (S C w+u) w ∈ C → X (S C w+u) w-X (S C w) w ∈ Icc (-(2*r n)) (2*r n) := by
      filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem (hA C isClosed_Icc)] with w hw wa u hu
      have hc := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
        X w C isClosed_Icc hw).2 _ (hsT C w wa)
      exact ⟨by linarith [hc.2,hu.1],by linarith [hc.1,hu.2]⟩
    have he : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ C → w ∈ A C ∧ S C w ≤ t := by
      filter_upwards [hr] with w hw t ht htC
      have hh := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
        X w C isClosed_Icc hw).1 t ht htC
      change τ C w ≤ (t:WithTop NNReal) at hh
      have he := ne_top_of_le_ne_top WithTop.coe_ne_top hh
      refine ⟨he,?_⟩
      rw [hsT C w he] at hh
      exact WithTop.coe_le_coe.mp hh
    exact (hR C isClosed_Icc (Icc (-(2*r n)) (2*r n)) ∅ C
      measurableSet_Icc MeasurableSet.empty measurableSet_Icc
      (Eventually.of_forall fun _ _ hz => hz.elim) hhi).2 he
