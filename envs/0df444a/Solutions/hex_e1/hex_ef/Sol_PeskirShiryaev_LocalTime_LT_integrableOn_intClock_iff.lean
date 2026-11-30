-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.LT.integrableOn_intClock_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:53:32.76233+00:00
-- url     : https://prove2.me/submissions/853050b4-a87a-4c8d-85ce-68ee64ab505c

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT

variable {Ω : Type*} [MeasurableSpace Ω]

namespace AAux

omit [MeasurableSpace Ω] in
lemma path_eq_value (K : IncreasingClock Ω) (ω : Ω) (r : ℝ) :
    K.path ω r = K.value r.toNNReal ω := by
  rcases le_total r 0 with hr | hr
  · rw [K.zero_nonpos ω r hr, Real.toNNReal_of_nonpos hr]; exact (K.value_zero ω).symm
  · simp [IncreasingClock.value, Real.coe_toNNReal _ hr]

lemma path_ext {K₁ K₂ : IncreasingClock Ω} {ω : Ω} (h : ∀ t, K₁.value t ω = K₂.value t ω) :
    K₁.path ω = K₂.path ω :=
  StieltjesFunction.ext fun r => by rw [path_eq_value, path_eq_value, h]

lemma nullSingleton (f : StieltjesFunction ℝ) (hf : Continuous f) :
    NullSingletonClass f.measure := by
  constructor
  intro x
  rw [StieltjesFunction.measure_singleton]
  have : Function.leftLim f x = f x :=
    leftLim_eq_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp [this]

end AAux

open AAux

theorem continuous_clockIntegral_pf {K : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure) :
    Continuous (fun t => clockIntegral K H t ω) := by
  have := nullSingleton (K.path ω) (K.continuous ω)
  rw [continuous_iff_continuousAt]
  intro t0
  have hcont : ContinuousOn (fun x : ℝ => ∫ s in Set.Ioc 0 x, H s.toNNReal ω ∂(K.path ω).measure)
      (Set.Icc 0 ((t0 + 1 : ℝ≥0) : ℝ)) := by
    apply intervalIntegral.continuousOn_primitive
    rw [integrableOn_Icc_iff_integrableOn_Ioc' (ha := by rw [measure_singleton]; exact ENNReal.zero_ne_top)]
    exact hint _
  have h1 : ContinuousWithinAt (fun t : ℝ≥0 => clockIntegral K H t ω) (Set.Iic (t0 + 1)) t0 := by
    have hm : Set.MapsTo (fun t : ℝ≥0 => (t : ℝ)) (Set.Iic (t0 + 1))
        (Set.Icc 0 ((t0 + 1 : ℝ≥0) : ℝ)) := by
      intro t ht
      exact ⟨t.2, by exact_mod_cast ht⟩
    have ht0 : t0 ∈ Set.Iic (t0 + 1) := le_of_lt (lt_add_one t0)
    exact (hcont _ (hm ht0)).comp NNReal.continuous_coe.continuousWithinAt hm
  exact h1.continuousAt (Iic_mem_nhds (lt_add_one t0))

lemma A_good_of {K : IncreasingClock Ω} {h : ℝ≥0 → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ h t ω)
    {ω : Ω} (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure) :
    IntClockGood K h ω := by
  refine ⟨continuous_clockIntegral_pf hint, ?_, ?_⟩
  · intro a b hab
    unfold clockIntegral
    apply setIntegral_mono_set (hint b)
    · exact ae_of_all _ fun s => hnn _ _
    · exact (Set.Ioc_subset_Ioc_right (by exact_mod_cast hab)).eventuallyLE
  · simp [clockIntegral]

theorem intClock_value_pf {K : IncreasingClock Ω} {h : ℝ≥0 → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ h t ω)
    {ω : Ω} (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (t : ℝ≥0) : (intClock K h).value t ω = clockIntegral K h t ω := by
  have hg := A_good_of hnn hint
  unfold intClock
  rw [clockOf_value]
  simp [hg]

namespace AAux

lemma intClock_measure {K : IncreasingClock Ω} {h : ℝ≥0 → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ h t ω)
    {ω : Ω} (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure) :
    ((intClock K h).path ω).measure = ((K.path ω).measure.restrict (Set.Ioi 0)).withDensity
      (fun s => ENNReal.ofReal (h s.toNNReal ω)) := by
  apply Measure.ext_of_Ioc'
  · intro a b _
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  · intro a b hab
    rw [StieltjesFunction.measure_Ioc, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    rw [path_eq_value, path_eq_value, intClock_value_pf hnn hint, intClock_value_pf hnn hint]
    have hset : Set.Ioc a b ∩ Set.Ioi 0 = Set.Ioc (a.toNNReal : ℝ) (b.toNNReal : ℝ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, Real.coe_toNNReal']
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨max_lt h1 h3, le_max_of_le_left h2⟩
      · rintro ⟨h1, h2⟩
        have h3 : 0 < x := lt_of_le_of_lt (le_max_right _ _) h1
        refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, ?_⟩, h3⟩
        rcases le_total b 0 with hb | hb
        · rw [max_eq_right hb] at h2; linarith
        · rwa [max_eq_left hb] at h2
    rw [hset]
    have hab' : (a.toNNReal : ℝ) ≤ b.toNNReal := by
      exact_mod_cast Real.toNNReal_le_toNNReal hab.le
    have h0 : (0 : ℝ) ≤ a.toNNReal := NNReal.coe_nonneg _
    have hunion : Set.Ioc 0 (b.toNNReal : ℝ) =
        Set.Ioc 0 (a.toNNReal : ℝ) ∪ Set.Ioc (a.toNNReal : ℝ) b.toNNReal :=
      (Set.Ioc_union_Ioc_eq_Ioc h0 hab').symm
    have hdisj : Disjoint (Set.Ioc 0 (a.toNNReal : ℝ)) (Set.Ioc (a.toNNReal : ℝ) b.toNNReal) :=
      Set.disjoint_left.2 fun x hx hy => by
        simp only [Set.mem_Ioc] at hx hy; linarith [hx.2, hy.1]
    have i2 : IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc (a.toNNReal : ℝ) b.toNNReal)
        (K.path ω).measure :=
      (hint b.toNNReal).mono_set (Set.Ioc_subset_Ioc_left h0)
    unfold clockIntegral
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hint a.toNNReal) i2,
      add_sub_cancel_left, ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ => hnn _ _)]

lemma intClock_restrict {K : IncreasingClock Ω} {h : ℝ≥0 → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ h t ω)
    {ω : Ω} (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (t : ℝ≥0) :
    ((intClock K h).path ω).measure.restrict (Set.Ioc 0 (t : ℝ)) =
      ((K.path ω).measure.restrict (Set.Ioc 0 (t : ℝ))).withDensity
        (fun s => (((h s.toNNReal ω).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
  rw [intClock_measure hnn hint, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self]
  rfl

end AAux

theorem clockIntegral_intClock_pf {K : IncreasingClock Ω} {h H : ℝ≥0 → Ω → ℝ}
    (hnn : ∀ t ω, 0 ≤ h t ω) {ω : Ω}
    (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (hhm : Measurable (fun s : ℝ => h s.toNNReal ω))
    (hHm : Measurable (fun s : ℝ => H s.toNNReal ω)) (t : ℝ≥0) :
    clockIntegral (intClock K h) H t ω = clockIntegral K (fun s w => h s w * H s w) t ω := by
  unfold clockIntegral
  rw [intClock_restrict hnn hint t, integral_withDensity_eq_integral_smul hhm.real_toNNReal]
  congr 1
  funext s
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hnn _ _)]

theorem integrableOn_intClock_iff_pf {K : IncreasingClock Ω} {h H : ℝ≥0 → Ω → ℝ}
    (hnn : ∀ t ω, 0 ≤ h t ω) {ω : Ω}
    (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (hhm : Measurable (fun s : ℝ => h s.toNNReal ω))
    (hHm : Measurable (fun s : ℝ => H s.toNNReal ω)) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) ((intClock K h).path ω).measure
      ↔ IntegrableOn (fun s : ℝ => h s.toNNReal ω * H s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
          (K.path ω).measure := by
  rw [IntegrableOn, intClock_restrict hnn hint t,
    integrable_withDensity_iff_integrable_smul hhm.real_toNNReal, IntegrableOn]
  have : (fun s : ℝ => (h s.toNNReal ω).toNNReal • H s.toNNReal ω) =
      fun s : ℝ => h s.toNNReal ω * H s.toNNReal ω := by
    funext s
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hnn _ _)]
  rw [this]

namespace AAux

lemma clockAdd_path (K₁ K₂ : IncreasingClock Ω) (ω : Ω) :
    (clockAdd K₁ K₂).path ω = K₁.path ω + K₂.path ω := by
  ext r
  rw [StieltjesFunction.add_apply, path_eq_value, path_eq_value, path_eq_value]
  simp [clockAdd]

lemma clockScale_path (a : ℝ≥0) (K : IncreasingClock Ω) (ω : Ω) :
    (clockScale a K).path ω = a • K.path ω := by
  ext r
  change _ = (a : ℝ) * K.path ω r
  rw [path_eq_value, path_eq_value]
  simp [clockScale]

end AAux

theorem clockIntegral_clockAdd_pf {K₁ K₂ : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {t : ℝ≥0}
    (h₁ : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₁.path ω).measure)
    (h₂ : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₂.path ω).measure) :
    clockIntegral (clockAdd K₁ K₂) H t ω = clockIntegral K₁ H t ω + clockIntegral K₂ H t ω := by
  unfold clockIntegral
  rw [clockAdd_path, StieltjesFunction.measure_add, Measure.restrict_add,
    integral_add_measure h₁ h₂]

theorem integrableOn_clockAdd_iff_pf {K₁ K₂ : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {t : ℝ≥0} :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) ((clockAdd K₁ K₂).path ω).measure
      ↔ IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₁.path ω).measure ∧
        IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₂.path ω).measure := by
  rw [IntegrableOn, clockAdd_path, StieltjesFunction.measure_add, Measure.restrict_add,
    integrable_add_measure]
  rfl

theorem clockIntegral_clockScale_pf (a : ℝ≥0) (K : IncreasingClock Ω) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    clockIntegral (clockScale a K) H t ω = (a : ℝ) * clockIntegral K H t ω := by
  unfold clockIntegral
  rw [clockScale_path, StieltjesFunction.measure_smul, Measure.restrict_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

theorem integrableOn_clockScale_pf {a : ℝ≥0} {K : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {t : ℝ≥0}
    (h : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
      ((clockScale a K).path ω).measure := by
  rw [IntegrableOn, clockScale_path, StieltjesFunction.measure_smul, Measure.restrict_smul]
  exact Integrable.smul_measure_nnreal h

theorem clockIntegral_congr_clock_pf {K₁ K₂ : IncreasingClock Ω} {ω : Ω}
    (h : ∀ t, K₁.value t ω = K₂.value t ω) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    clockIntegral K₁ H t ω = clockIntegral K₂ H t ω ∧
      (IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₁.path ω).measure ↔
        IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₂.path ω).measure) := by
  exact ⟨by simp only [clockIntegral, path_ext h], by rw [path_ext h]⟩

theorem integrableOn_of_bound_pf {K : IncreasingClock Ω} {H B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hHm : Measurable (fun s : ℝ => H s.toNNReal ω)) (hB : Continuous (fun t => B t ω))
    (hHB : ∀ t, |H t ω| ≤ B t ω) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image hB.continuousOn
  refine IntegrableOn.of_bound measure_Ioc_lt_top hHm.aestronglyMeasurable C ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
  rw [Real.norm_eq_abs]
  refine (hHB _).trans (hC ⟨x.toNNReal, ⟨bot_le, ?_⟩, rfl⟩)
  exact Real.toNNReal_le_iff_le_coe.2 hx.2

end PeskirShiryaev.LocalTime.LT

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    {K : IncreasingClock Ω} {h H : ℝ≥0 → Ω → ℝ}
    (hnn : ∀ t ω, 0 ≤ h t ω) {ω : Ω}
    (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (hhm : Measurable (fun s : ℝ => h s.toNNReal ω))
    (hHm : Measurable (fun s : ℝ => H s.toNNReal ω)) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) ((intClock K h).path ω).measure
      ↔ IntegrableOn (fun s : ℝ => h s.toNNReal ω * H s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
          (K.path ω).measure :=
  PeskirShiryaev.LocalTime.LT.integrableOn_intClock_iff_pf hnn hint hhm hHm t
