-- Prove2me | solution 1 for predictableCompensationFromMeasurableRandomMeasureRectanglesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:56:35.132557+00:00
-- url     : https://prove2.me/submissions/e74ace0b-05bf-478b-8cb8-be8e8b23559c

import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Theorems.hex_d3.hex_1d.Thm_AvramDividend_Classical_avram_wave4_p1_finite_marked_predictable_measure_unique
import Theorems.hex_8b.hex_ad.Thm_AvramDividend_Classical_ripple_predictable_le_ambient_product
open MeasureTheory ProbabilityTheory Filter Topology LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
private theorem localFiniteMarkedKernelGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (U : Set (Real × E)) (hU : MeasurableSet U)
    (hFin : ∀ᵐ w ∂P, R w U ≠ ⊤) :
    ∃ κ : ProbabilityTheory.Kernel Omega (Real × E),
      (∀ w, IsFiniteMeasure (κ w)) ∧
      (∀ᵐ w ∂P, κ w = (R w).restrict U) := by
  classical
  let R' : Omega → Measure (Real × E) := fun w =>
    if R w U = ⊤ then 0 else (R w).restrict U
  have hR' : Measurable R' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have hEq : (fun w => R' w S) =
        fun w => if R w U = ⊤ then 0 else R w (S ∩ U) := by
      funext w
      by_cases hw : R w U = ⊤ <;> simp [R', hw, Measure.restrict_apply hS]
    rw [hEq]
    exact Measurable.ite ((hR U hU) (measurableSet_singleton ⊤))
      measurable_const (hR _ (hS.inter hU))
  let κ : ProbabilityTheory.Kernel Omega (Real × E) := ⟨R', hR'⟩
  refine ⟨κ, ?_, ?_⟩
  · intro w
    constructor
    change R' w Set.univ < ⊤
    by_cases hw : R w U = ⊤
    · simp [R', hw]
    · simpa [R', hw] using lt_top_iff_ne_top.mpr hw
  · filter_upwards [hFin] with w hw
    change R' w = _
    simp [R', hw]


private theorem finiteKernelMarkedPushforwardMeasurableGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (κ : ProbabilityTheory.Kernel Omega (Real × E))
    (hκ : ∀ w, IsFiniteMeasure (κ w)) :
    Measurable (fun w => Measure.map
      (fun z : Real × E => ((z.1.toNNReal, w), z.2)) (κ w)) := by
  let J : Omega × (Real × E) → ((NNReal × Omega) × E) :=
    fun z => ((z.2.1.toNNReal, z.1), z.2.2)
  have hJ : Measurable J :=
    ((continuous_real_toNNReal.measurable.comp measurable_snd.fst).prodMk
      measurable_fst).prodMk measurable_snd.snd
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have he : (fun w => (Measure.map (fun z : Real × E =>
      ((z.1.toNNReal, w), z.2)) (κ w)) S) =
      fun w => κ w (Prod.mk w ⁻¹' (J ⁻¹' S)) := by
    funext w
    exact Measure.map_apply (hJ.comp measurable_prodMk_left) hS
  rw [he]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite (hJ hS) hκ


private theorem predictableMarkedProductLeAmbientGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega)) :
    F.predictable.prod (inferInstance : MeasurableSpace E) ≤
      (inferInstance : MeasurableSpace ((NNReal × Omega) × E)) := by
  have hPred := AvramDividend.Classical.ripple_predictable_le_ambient_product F
  have hfst : @Measurable ((NNReal × Omega) × E) (NNReal × Omega)
      inferInstance F.predictable Prod.fst :=
    fun S hS => (hPred S hS).preimage measurable_fst
  have hpair : @Measurable ((NNReal × Omega) × E) ((NNReal × Omega) × E)
      inferInstance (F.predictable.prod inferInstance) (fun z => (z.1, z.2)) :=
    hfst.prodMk measurable_snd
  intro S hS
  simpa using hpair hS


private theorem markedClockRectangleEvalGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (M : @Measure ((NNReal × Omega) × E) (F.predictable.prod inferInstance))
    (hM : ∀ f : ((NNReal × Omega) × E) → ENNReal, Measurable[F.predictable.prod inferInstance] f →
      (∫⁻ p, f p ∂M) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P))
    (D : Set NNReal) (hD : MeasurableSet D)
    (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hDC : MeasurableSet[F.predictable.prod inferInstance] ((D ×ˢ A) ×ˢ C)) :
    M ((D ×ˢ A) ×ˢ C) =
      ∫⁻ w, R w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)) *
        A.indicator (fun _ => (1 : ENNReal)) w ∂P := by
  classical
  let S : Set ((NNReal × Omega) × E) := (D ×ˢ A) ×ˢ C
  let U : Set (Real × E) := Set.Icc (0 : Real) (t : Real) ×ˢ B
  let V : Set (Real × E) :=
    (Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)
  let g : ((NNReal × Omega) × E) → ENNReal := S.indicator 1
  have hg : Measurable[F.predictable.prod inferInstance] g :=
    measurable_const.indicator hDC
  have hI : (∫⁻ p, g p ∂M) = M S := lintegral_indicator_one hDC
  have hU : MeasurableSet U := measurableSet_Icc.prod hB
  have hV : MeasurableSet V :=
    (measurableSet_Icc.inter (hD.preimage continuous_real_toNNReal.measurable)).prod
      (hB.inter hC)
  have hVU : V ⊆ U := fun _ hz => ⟨hz.1.1, hz.2.1⟩
  change M S = _
  rw [← hI, hM g hg]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ A
  · have he : Set.EqOn (fun z : Real × E => g ((z.1.toNNReal, w), z.2))
        (V.indicator (1 : (Real × E) → ENNReal)) U := by
      intro z hz
      have hz1 : z.1 ∈ Set.Icc (0 : Real) (t : Real) := hz.1
      have hz2 : z.2 ∈ B := hz.2
      simp [g, S, V, Set.indicator, hw, hz1, hz2]
    rw [setLIntegral_congr_fun hU he, lintegral_indicator_one hV,
      Measure.restrict_apply hV, Set.inter_eq_left.mpr hVU]
    simp [Set.indicator_of_mem hw, V]
  · have he : (fun z : Real × E => g ((z.1.toNNReal, w), z.2)) =
        fun _ => (0 : ENNReal) := by
      funext z
      simp [g, S, Set.indicator, hw]
    rw [he]
    simp [Set.indicator_of_notMem hw]


private theorem closedTimeBandIntensityFiniteGenericV1Aux
    {E : Type} [MeasurableSpace E]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (t : NNReal) (B : Set E) (hB : levyMeasure B < ⊤) :
    referenceIntensity levyMeasure (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤ := by
  have h : Set.Icc (0 : Real) (t : Real) ∩ Set.Ici 0 =
      Set.Icc (0 : Real) (t : Real) := Set.inter_eq_left.mpr (fun _ hx => hx.1)
  rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc,
    h, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne


private theorem predictableClockInitialCountsAgreeGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hEval : ∀ S : Set (Real × E), MeasurableSet S → Measurable (fun w => R w S))
    (hMean : ∀ S : Set (Real × E), MeasurableSet S →
      (∫⁻ w, R w S ∂P) = referenceIntensity levyMeasure S)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, R omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hA : MeasurableSet[F 0] A) :
    (∫⁻ w, R w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal)) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal)) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by
  classical
  have he : Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal) =
      ({0} : Set Real) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff,
      Real.toNNReal_eq_zero]
    constructor
    · rintro ⟨⟨hs0, _⟩, hsle⟩
      exact le_antisymm hsle hs0
    · rintro rfl
      exact ⟨⟨le_rfl, t.2⟩, le_rfl⟩
  rw [he]
  have hzero : referenceIntensity levyMeasure (({0} : Set Real) ×ˢ (B ∩ C)) = 0 := by
    rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton 0)]
    simp
  rw [hzero]
  simp only [zero_mul, lintegral_zero]
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∫⁻ w, R w (({0} : Set Real) ×ˢ (B ∩ C)) ∂P := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ A <;> simp [Set.indicator, hw]
    _ = 0 := (hMean _
      ((measurableSet_singleton 0).prod (hB.inter hC))).trans hzero


private theorem predictableClockFutureCountsAgreeGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hEval : ∀ S : Set (Real × E), MeasurableSet S → Measurable (fun w => R w S))
    (hMean : ∀ S : Set (Real × E), MeasurableSet S →
      (∫⁻ w, R w S ∂P) = referenceIntensity levyMeasure S)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, R omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (i : NNReal) (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hA : MeasurableSet[F i] A) :
    (∫⁻ w, R w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' Set.Ioi i) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' Set.Ioi i) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by
  classical
  have he : Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' Set.Ioi i =
      Set.Ioc (i : Real) (t : Real) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hs0, hst⟩, his⟩
      have hc : (i : Real) < (s.toNNReal : Real) := by exact_mod_cast his
      rw [Real.coe_toNNReal _ hs0] at hc
      exact ⟨hc, hst⟩
    · rintro ⟨his, hst⟩
      have hs0 : 0 ≤ s := i.2.trans his.le
      refine ⟨⟨hs0, hst⟩, ?_⟩
      have hc : (i : Real) < (s.toNNReal : Real) := by rwa [Real.coe_toNNReal _ hs0]
      exact_mod_cast hc
  rw [he]
  by_cases hit : i ≤ t
  · rw [hRect i t (B ∩ C) A hit (hB.inter hC) hA]
    have hg : Measurable (A.indicator (fun _ => (1 : ENNReal))) :=
      measurable_const.indicator (F.le i _ hA)
    have hI : (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w ∂P) = P A :=
      lintegral_indicator_one (F.le i _ hA)
    rw [lintegral_const_mul _ hg, hI]
  · have hreal : ¬ (i : Real) ≤ (t : Real) := by exact_mod_cast hit
    have hempty : Set.Ioc (i : Real) (t : Real) = ∅ := by
      ext s
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false]
      exact iff_false_intro (fun hs => hreal (hs.1.le.trans hs.2))
    simp [hempty]


private theorem predictableClockGeneratorCountsAgreeGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hEval : ∀ S : Set (Real × E), MeasurableSet S → Measurable (fun w => R w S))
    (hMean : ∀ S : Set (Real × E), MeasurableSet S →
      (∫⁻ w, R w S ∂P) = referenceIntensity levyMeasure S)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, R omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (D : Set NNReal) (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hGen : (D = {0} ∧ MeasurableSet[F 0] A) ∨
      (∃ i : NNReal, D = Set.Ioi i ∧ MeasurableSet[F i] A)) :
    (∫⁻ w, R w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by
  rcases hGen with ⟨rfl, hA⟩ | ⟨i, rfl, hA⟩
  · exact predictableClockInitialCountsAgreeGenericV1Aux P levyMeasure F R hEval hMean hRect t B hB A C hC hA
  · exact predictableClockFutureCountsAgreeGenericV1Aux P levyMeasure F R hEval hMean hRect t B hB i A C hC hA


private theorem finiteMarkedClockMeasureGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (hFin : ∀ᵐ w ∂P, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤) :
    ∃ M : @Measure ((NNReal × Omega) × E) (F.predictable.prod inferInstance),
      ∀ f : ((NNReal × Omega) × E) → ENNReal, Measurable[F.predictable.prod inferInstance] f →
        AEMeasurable (fun w => ∫⁻ z in (Set.Icc (0 : Real) (t : Real) ×ˢ B),
          f ((z.1.toNNReal, w), z.2) ∂(R w)) P ∧
        (∫⁻ p, f p ∂M) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) := by
  let U : Set (Real × E) := Set.Icc (0 : Real) (t : Real) ×ˢ B
  obtain ⟨κ, hκ, hκeq⟩ := localFiniteMarkedKernelGenericV1Aux P R hR U (measurableSet_Icc.prod hB) hFin
  let K : Omega → Measure ((NNReal × Omega) × E) := fun w =>
    Measure.map (fun z => ((z.1.toNNReal, w), z.2)) (κ w)
  have hK : Measurable K := finiteKernelMarkedPushforwardMeasurableGenericV1Aux κ hκ
  have hle := predictableMarkedProductLeAmbientGenericV1Aux (E := E) F
  refine ⟨(P.bind K).trim hle, fun f hf => ?_⟩
  have hf0 : Measurable f := hf.mono hle le_rfl
  have he : (fun w => ∫⁻ p, f p ∂(K w)) =ᵐ[P]
      (fun w => ∫⁻ z in U, f ((z.1.toNNReal, w), z.2) ∂(R w)) := by
    filter_upwards [hκeq] with w hw
    have hJ : Measurable (fun z : Real × E => ((z.1.toNNReal, w), z.2)) :=
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        measurable_const).prodMk measurable_snd
    change (∫⁻ p, f p ∂(Measure.map (fun z => ((z.1.toNNReal, w), z.2)) (κ w))) = _
    rw [lintegral_map hf0 hJ, hw]
  refine ⟨((Measure.measurable_lintegral hf0).comp hK).aemeasurable.congr he, ?_⟩
  rw [lintegral_trim hle hf, Measure.lintegral_bind hK.aemeasurable hf0.aemeasurable]
  exact lintegral_congr_ae he


private theorem predictableCompensationFiniteBandFromRectangleCountsGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hEval : ∀ S : Set (Real × E), MeasurableSet S → Measurable (fun w => R w S))
    (hMean : ∀ S : Set (Real × E), MeasurableSet S →
      (∫⁻ w, R w S ∂P) = referenceIntensity levyMeasure S)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, R omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (hBfin : levyMeasure B < ⊤)
    (f : ((NNReal × Omega) × E) → ENNReal) (hf : Measurable[F.predictable.prod inferInstance] f) :
    (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) =
    (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(referenceIntensity levyMeasure) ∂P) := by
  have hU : MeasurableSet (Set.Icc (0 : Real) (t : Real) ×ˢ B) :=
    measurableSet_Icc.prod hB
  have hfin := closedTimeBandIntensityFiniteGenericV1Aux levyMeasure t B hBfin
  have hR : ∀ᵐ w ∂P, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤ := by
    have hI : (∫⁻ w, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ∂P) ≠ ⊤ := by
      rw [hMean _ hU]
      exact hfin
    exact (ae_lt_top (hEval _ hU) hI).mono (fun _ h => h.ne)
  obtain ⟨M, hM⟩ := finiteMarkedClockMeasureGenericV1Aux P F R
    hEval t B hB hR
  obtain ⟨Q, hQ⟩ := finiteMarkedClockMeasureGenericV1Aux P F (fun _ => referenceIntensity levyMeasure)
    (fun _ _ => measurable_const) t B hB (Filter.Eventually.of_forall (fun _ => hfin))
  have hMass : M Set.univ =
      ∫⁻ w, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ∂P := by
    simpa only [lintegral_one, Measure.restrict_apply_univ] using
      (hM (fun _ => 1) measurable_const).2
  letI : IsFiniteMeasure M := ⟨by
    rw [hMass, hMean _ hU]
    exact lt_top_iff_ne_top.mpr hfin⟩
  have hAgree (D : Set NNReal) (A : Set Omega) (C : Set E)
      (hD : MeasurableSet D) (hC : MeasurableSet C)
      (hDC : MeasurableSet[F.predictable.prod inferInstance] ((D ×ˢ A) ×ˢ C))
      (hGen : (D = {0} ∧ MeasurableSet[F 0] A) ∨
        (∃ i : NNReal, D = Set.Ioi i ∧ MeasurableSet[F i] A)) :
      M ((D ×ˢ A) ×ˢ C) = Q ((D ×ˢ A) ×ˢ C) := by
    rw [markedClockRectangleEvalGenericV1Aux P F R t B hB M (fun g hg => (hM g hg).2)
        D hD A C hC hDC,
      markedClockRectangleEvalGenericV1Aux P F (fun _ => referenceIntensity levyMeasure)
        t B hB Q (fun g hg => (hQ g hg).2) D hD A C hC hDC]
    exact predictableClockGeneratorCountsAgreeGenericV1Aux P levyMeasure F R hEval hMean hRect t B hB D A C hC hGen
  have he : M = Q :=
    AvramDividend.Classical.avram_wave4_p1_finite_marked_predictable_measure_unique F M Q
      (fun A C hA hC =>
        hAgree {0} A C (measurableSet_singleton 0) hC
          ((measurableSet_predictable_singleton_bot_prod hA).prod hC) (Or.inl ⟨rfl, hA⟩))
      (fun i A C hA hC =>
        hAgree (Set.Ioi i) A C measurableSet_Ioi hC
          ((measurableSet_predictable_Ioi_prod hA).prod hC) (Or.inr ⟨i, rfl, hA⟩))
  rw [← (hM f hf).2, ← (hQ f hf).2, he]


private theorem markedExpectedIntegralExhaustionGenericV1Aux
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (t : NNReal) (B : Nat → Set E) (hB : ∀ n, MeasurableSet (B n))
    (hmono : Monotone B) (hcover : (⋃ n, B n) = Set.univ)
    (hFin : ∀ n, ∀ᵐ w ∂P, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤)
    (f : ((NNReal × Omega) × E) → ENNReal) (hf : Measurable[F.predictable.prod inferInstance] f) :
    (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) =
    ⨆ n, (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ (B n),
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) := by
  let U : Nat → Set (Real × E) := fun n =>
    Set.Icc (0 : Real) (t : Real) ×ˢ B n
  let G : Nat → Omega → ENNReal := fun n w =>
    ∫⁻ z in U n, f ((z.1.toNNReal, w), z.2) ∂(R w)
  have hG : ∀ n, AEMeasurable (G n) P := by
    intro n
    obtain ⟨M, hM⟩ := finiteMarkedClockMeasureGenericV1Aux P F R hR t (B n) (hB n) (hFin n)
    exact (hM f hf).1
  have hUmono : Monotone U := fun i j hij _ hz => ⟨hz.1, hmono hij hz.2⟩
  have hUcover : (⋃ n, U n) = Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      exact ⟨hn.1, Set.mem_univ _⟩
    · intro hz
      have hx : z.2 ∈ ⋃ n, B n := by rw [hcover]; exact Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n, hz.1, hn⟩
  have hdir : Directed (· ⊆ ·) U :=
    fun i j => ⟨max i j, hUmono (le_max_left _ _), hUmono (le_max_right _ _)⟩
  have he : (fun w => ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
      f ((z.1.toNNReal, w), z.2) ∂(R w)) = fun w => ⨆ n, G n w := by
    funext w
    rw [← hUcover]
    exact setLIntegral_iUnion_of_directed _ hdir
  rw [he]
  exact lintegral_iSup' hG
    (Filter.Eventually.of_forall (fun w i j hij => lintegral_mono_set (hUmono hij)))


theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hEval : ∀ S : Set (Real × E), MeasurableSet S → Measurable (fun w => R w S))
    (hMean : ∀ S : Set (Real × E), MeasurableSet S →
      (∫⁻ w, R w S ∂P) = referenceIntensity levyMeasure S)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, R omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (psi : Real → E → Omega → ENNReal)
    (hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Omega) × E => psi (z.1.1 : Real) z.2 z.1.2)) :
    ∀ t : NNReal,
      (∫⁻ omega, (∫⁻ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
        psi z.1 z.2 omega ∂(R omega)) ∂P) =
      (∫⁻ omega, (∫⁻ s in Set.Icc (0 : Real) (t : Real),
        (∫⁻ x, psi s x omega ∂levyMeasure) ∂volume) ∂P) := by
  intro t
  let f : ((NNReal × Omega) × E) → ENNReal := fun z =>
    psi (z.1.1 : Real) z.2 z.1.2
  let B : Nat → Set E := spanningSets levyMeasure
  have hB : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets levyMeasure
  have hm : Monotone B := fun _ _ h => spanningSets_mono h
  have hc : (⋃ n, B n) = Set.univ := iUnion_spanningSets levyMeasure
  have hfin (n : Nat) : referenceIntensity levyMeasure
      (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤ :=
    closedTimeBandIntensityFiniteGenericV1Aux levyMeasure t (B n) (measure_spanningSets_lt_top levyMeasure n)
  have hraw (n : Nat) : ∀ᵐ w ∂P, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤ := by
    have hU : MeasurableSet (Set.Icc (0 : Real) (t : Real) ×ˢ B n) := measurableSet_Icc.prod (hB n)
    have hI : (∫⁻ w, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ∂P) ≠ ⊤ := by
      rw [hMean _ hU]
      exact hfin n
    exact (ae_lt_top (hEval _ hU) hI).mono (fun _ h => h.ne)
  have hdet (n : Nat) : ∀ᵐ (_ : Omega) ∂P, referenceIntensity levyMeasure
      (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤ :=
    Filter.Eventually.of_forall (fun _ => hfin n)
  have hleft := markedExpectedIntegralExhaustionGenericV1Aux P F R
    hEval t B hB hm hc hraw f hPsi
  have hright := markedExpectedIntegralExhaustionGenericV1Aux P F (fun _ => referenceIntensity levyMeasure)
    (fun _ _ => measurable_const) t B hB hm hc hdet f hPsi
  have hfull : (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
      f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) =
      (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
        f ((z.1.toNNReal, w), z.2) ∂(referenceIntensity levyMeasure) ∂P) := by
    rw [hleft, hright]
    congr 1
    funext n
    exact predictableCompensationFiniteBandFromRectangleCountsGenericV1Aux P levyMeasure F R hEval hMean hRect
      t (B n) (hB n) (measure_spanningSets_lt_top levyMeasure n) f hPsi
  have hPred := AvramDividend.Classical.ripple_predictable_le_ambient_product F
  have hfst : @Measurable ((NNReal × Omega) × E) (NNReal × Omega)
      inferInstance F.predictable Prod.fst :=
    fun S hS => (hPred S hS).preimage measurable_fst
  have hpair : @Measurable ((NNReal × Omega) × E) ((NNReal × Omega) × E)
      inferInstance (F.predictable.prod inferInstance) (fun z => (z.1, z.2)) :=
    hfst.prodMk measurable_snd
  have hle : F.predictable.prod inferInstance ≤
      (inferInstance : MeasurableSpace ((NNReal × Omega) × E)) := by
    intro S hS
    simpa using hpair hS
  have hf0 : Measurable f := hPsi.mono hle le_rfl
  have hregion : (referenceIntensity levyMeasure).restrict
      (Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ) =
      ((volume : Measure Real).restrict (Set.Icc 0 (t : Real))).prod levyMeasure := by
    rw [referenceIntensity, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (fun _ hs => hs.1)]
  calc
    _ = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
          f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) := by
      apply lintegral_congr
      intro w
      apply setLIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
      intro z hz
      simp [f, Real.coe_toNNReal', max_eq_left hz.1.1]
    _ = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
          f ((z.1.toNNReal, w), z.2) ∂(referenceIntensity levyMeasure) ∂P) := hfull
    _ = _ := by
      apply lintegral_congr
      intro w
      have hfg : Measurable (fun z : Real × E => f ((z.1.toNNReal, w), z.2)) :=
        hf0.comp (((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          measurable_const).prodMk measurable_snd)
      rw [hregion, lintegral_prod _ hfg.aemeasurable]
      apply setLIntegral_congr_fun measurableSet_Icc
      intro s hs
      simp [f, Real.coe_toNNReal', max_eq_left hs.1]


