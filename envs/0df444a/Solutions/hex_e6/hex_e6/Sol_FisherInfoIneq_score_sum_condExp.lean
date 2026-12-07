-- Prove2me | solution 1 for FisherInfoIneq.score_sum_condExp
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T19:11:32.665515+00:00
-- url     : https://prove2.me/submissions/6f5b90bd-7287-4ca9-b2b4-35b3534f6f65

import Mathlib
import Definitions.hex_e1.hex_08.Def_FisherInfoIneq_IsACDensity
import Definitions.hex_c5.hex_29.Def_FisherInfoIneq_score

open MeasureTheory ProbabilityTheory Filter Set IsUnifLocDoublingMeasure
open scoped ENNReal Topology
open FisherInfoIneq

namespace FisherInfoIneqM1

lemma isACDensity_continuous {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    Continuous f := by
  have h1 : f = fun x => f 0 + ∫ t in (0 : ℝ)..x, g t := by
    ext x
    have := h.2.2.2 0 x
    linarith
  rw [h1]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h.2.2.1 a b) 0)

lemma isACDensity_locallyIntegrable {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    LocallyIntegrable g volume := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (h.2.2.1 (x - 1) (x + 1))

lemma isACDensity_ae_hasDerivAt {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    ∀ᵐ x ∂volume, HasDerivAt f (g x) x := by
  have hloc := isACDensity_locallyIntegrable h
  filter_upwards [(vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hloc] with x hx
  rw [hasDerivAt_iff_tendsto_slope]
  have hcompl : ({x}ᶜ : Set ℝ) = Iio x ∪ Ioi x := by
    ext y
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [show 𝓝[≠] x = 𝓝[Iio x ∪ Ioi x] x by rw [hcompl], nhdsWithin_union, tendsto_sup]
  constructor
  · have hleft := hx.comp (Real.tendsto_Icc_vitaliFamily_left x)
    refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      slope_def_field, smul_eq_mul]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le,
      ← h.2.2.2 y x]
    have hne : x - y ≠ 0 := by linarith
    have hne' : y - x ≠ 0 := by linarith
    field_simp
    ring
  · have hright := hx.comp (Real.tendsto_Icc_vitaliFamily_right x)
    refine hright.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      slope_def_field, smul_eq_mul]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le,
      ← h.2.2.2 x y]
    have hne : y - x ≠ 0 := by linarith
    field_simp

lemma isACDensity_ae_score_mul_eq {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    (fun x => (g x / f x) * f x) =ᵐ[volume] g := by
  filter_upwards [isACDensity_ae_hasDerivAt h] with x hx
  by_cases hfx : f x = 0
  · have hmin : IsLocalMin f x :=
      Filter.Eventually.of_forall fun y => by rw [hfx]; exact h.1 y
    have hgx : g x = 0 := hmin.hasDerivAt_eq_zero hx
    simp [hfx, hgx]
  · exact div_mul_cancel₀ (g x) hfx

lemma isACDensity_unique {μ : Measure ℝ} [IsFiniteMeasure μ] {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (h₁ : IsACDensity μ f₁ g₁) (h₂ : IsACDensity μ f₂ g₂) :
    f₁ = f₂ ∧ g₁ =ᵐ[volume] g₂ := by
  have hc₁ := isACDensity_continuous h₁
  have hc₂ := isACDensity_continuous h₂
  have hm₁ : Measurable (fun x => ENNReal.ofReal (f₁ x)) := hc₁.measurable.ennreal_ofReal
  have hm₂ : Measurable (fun x => ENNReal.ofReal (f₂ x)) := hc₂.measurable.ennreal_ofReal
  have hfin₁ : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂volume ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h₁.2.1]
    exact measure_ne_top μ Set.univ
  have hwd : volume.withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      volume.withDensity (fun x => ENNReal.ofReal (f₂ x)) := by
    rw [← h₁.2.1, ← h₂.2.1]
  have hae_enn : (fun x => ENNReal.ofReal (f₁ x)) =ᵐ[volume] (fun x => ENNReal.ofReal (f₂ x)) :=
    (withDensity_eq_iff hm₁.aemeasurable hm₂.aemeasurable hfin₁).mp hwd
  have hae : f₁ =ᵐ[volume] f₂ := by
    filter_upwards [hae_enn] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (h₁.1 x) (h₂.1 x)).mp hx
  have hf : f₁ = f₂ := (hc₁.ae_eq_iff_eq volume hc₂).mp hae
  refine ⟨hf, ?_⟩
  subst hf
  filter_upwards [isACDensity_ae_hasDerivAt h₁, isACDensity_ae_hasDerivAt h₂] with x hx₁ hx₂
  exact hx₁.unique hx₂

lemma isACDensity_score_ae_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {f g : ℝ → ℝ}
    (h : IsACDensity μ f g) :
    score μ =ᵐ[volume] fun x => g x / f x := by
  have hex : ∃ f' g' : ℝ → ℝ, IsACDensity μ f' g' := ⟨f, g, h⟩
  have hspec : IsACDensity μ hex.choose hex.choose_spec.choose := hex.choose_spec.choose_spec
  obtain ⟨hf, hg⟩ := isACDensity_unique hspec h
  have hscore : score μ = fun x => hex.choose_spec.choose x / hex.choose x := by
    unfold score
    rw [dif_pos hex]
  rw [hscore]
  filter_upwards [hg] with x hx
  rw [hx, congrFun hf x]

lemma isACDensity_ae_of_volume_ae {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g)
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂μ, p x := by
  rw [h.2.1]
  exact (withDensity_absolutelyContinuous volume _).ae_le hp

lemma isACDensity_congr_deriv {μ : Measure ℝ} {f g g' : ℝ → ℝ} (h : IsACDensity μ f g)
    (hgg' : g =ᵐ[volume] g') : IsACDensity μ f g' := by
  refine ⟨h.1, h.2.1, fun x y => (h.2.2.1 x y).congr_ae hgg'.restrict, fun x y => ?_⟩
  rw [h.2.2.2 x y]
  exact intervalIntegral.integral_congr_ae (hgg'.mono fun t ht _ => ht)

lemma integrable_deriv_of_score_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} (h : IsACDensity μ f g) (hρ : Integrable (score μ) μ) :
    Integrable g volume := by
  have hscore_ae : score μ =ᵐ[μ] fun x => g x / f x :=
    isACDensity_ae_of_volume_ae h (isACDensity_score_ae_eq h)
  have h1 : Integrable (fun x => g x / f x) (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
    rw [← h.2.1]
    exact hρ.congr hscore_ae
  have hsm_f : Measurable (fun x => ENNReal.ofReal (f x)) :=
    (isACDensity_continuous h).measurable.ennreal_ofReal
  have h2 : Integrable (fun x => g x / f x * (ENNReal.ofReal (f x)).toReal) volume :=
    (integrable_withDensity_iff hsm_f (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h1
  refine h2.congr ?_
  filter_upwards [isACDensity_ae_score_mul_eq h] with x hx
  rw [ENNReal.toReal_ofReal (h.1 x), hx]

lemma bounded_of_isACDensity_integrable {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g)
    (hg : Integrable g volume) : ∀ x, f x ≤ f 0 + ∫ t, ‖g t‖ := by
  intro x
  have hsub : f x - f 0 = ∫ t in (0 : ℝ)..x, g t := h.2.2.2 0 x
  have hle : ‖∫ t in (0 : ℝ)..x, g t‖ ≤ ∫ t, ‖g t‖ := by
    calc ‖∫ t in (0 : ℝ)..x, g t‖
      _ ≤ |∫ t in (0 : ℝ)..x, ‖g t‖| := intervalIntegral.norm_integral_le_abs_integral_norm
      _ = ∫ t in Set.uIoc 0 x, ‖g t‖ := by
          rcases le_total 0 x with h0x | hx0
          · rw [intervalIntegral.integral_of_le h0x, Set.uIoc_of_le h0x,
              abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          · rw [intervalIntegral.integral_of_ge hx0, Set.uIoc_of_ge hx0, abs_neg,
              abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      _ ≤ ∫ t, ‖g t‖ := setIntegral_le_integral hg.norm (Eventually.of_forall fun _ => norm_nonneg _)
  have h1 : f x - f 0 ≤ ‖f x - f 0‖ := Real.le_norm_self _
  linarith [hsub ▸ hle]

lemma setIntegral_withDensity_ofReal {f h : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ x in A, h x ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) =
    ∫ x in A, f x * h x ∂volume := by
  rw [← integral_indicator hA,
    integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator hA]
  congr 1; ext x
  by_cases hx : x ∈ A
  · simp [hx, ENNReal.toReal_ofReal (hf0 x), smul_eq_mul]
  · simp [hx]

end FisherInfoIneqM1

open FisherInfoIneqM1

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N₁ N₂ : Ω → ℝ) (hN₁ : Measurable N₁) (hN₂ : Measurable N₂) (hind : IndepFun N₁ N₂ P)
    (hAC : ∃ f g : ℝ → ℝ, IsACDensity (P.map N₁) f g)
    (hρ : Integrable (fun ω => score (P.map N₁) (N₁ ω)) P) :
    (∃ f g : ℝ → ℝ, IsACDensity (P.map (N₁ + N₂)) f g) ∧
    (fun ω => score (P.map (N₁ + N₂)) (N₁ ω + N₂ ω)) =ᵐ[P]
      P[fun ω => score (P.map N₁) (N₁ ω) | MeasurableSpace.comap (N₁ + N₂) inferInstance] := by
  set μ₁ := P.map N₁
  set μ₂ := P.map N₂
  have : IsProbabilityMeasure μ₁ := Measure.isProbabilityMeasure_map hN₁.aemeasurable
  have : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map hN₂.aemeasurable
  obtain ⟨f, g₀, hAC₁₀⟩ := hAC
  have hcf : Continuous f := isACDensity_continuous hAC₁₀
  have hscore_meas : AEStronglyMeasurable (score μ₁) μ₁ := by
    have h1 := isACDensity_ae_of_volume_ae hAC₁₀ (isACDensity_score_ae_eq hAC₁₀)
    have h2 : AEStronglyMeasurable (fun x => g₀ x / f x) volume := by
      have hmul : AEStronglyMeasurable (fun x => g₀ x * (f x)⁻¹) volume :=
        (isACDensity_locallyIntegrable hAC₁₀).aestronglyMeasurable.mul
          hcf.measurable.inv.aestronglyMeasurable
      simpa [div_eq_mul_inv] using hmul
    have h3 : AEStronglyMeasurable (fun x => g₀ x / f x) μ₁ := by
      rw [hAC₁₀.2.1]
      exact h2.mono_ac (withDensity_absolutelyContinuous _ _)
    exact h3.congr (h1.mono fun _ hx => hx.symm)
  have hρ_map : Integrable (score μ₁) μ₁ :=
    (integrable_map_measure hscore_meas hN₁.aemeasurable).mpr hρ
  have hg₀_int : Integrable g₀ volume := integrable_deriv_of_score_integrable hAC₁₀ hρ_map
  set g : ℝ → ℝ := hg₀_int.aestronglyMeasurable.mk g₀
  have hgg : g₀ =ᵐ[volume] g := hg₀_int.aestronglyMeasurable.ae_eq_mk
  have hsm_g : StronglyMeasurable g := hg₀_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_int : Integrable g volume := hg₀_int.congr hgg
  have hAC₁ : IsACDensity μ₁ f g := isACDensity_congr_deriv hAC₁₀ hgg
  set C : ℝ := f 0 + ∫ t, ‖g t‖
  have hf_le : ∀ x, f x ≤ C := bounded_of_isACDensity_integrable hAC₁ hg_int
  set F : ℝ → ℝ := fun z => ∫ y, f (z - y) ∂μ₂
  set G : ℝ → ℝ := fun z => ∫ y, g (z - y) ∂μ₂
  have hF_nonneg : ∀ z, 0 ≤ F z := fun z => integral_nonneg fun y => hAC₁.1 (z - y)
  have hf_int_y : ∀ z, Integrable (fun y => f (z - y)) μ₂ := by
    intro z
    refine Integrable.of_bound
      ((hcf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) C
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hAC₁.1 _)]
    exact hf_le _
  have hprod : P.map (fun ω => (N₁ ω, N₂ ω)) = μ₁.prod μ₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hN₁.aemeasurable hN₂.aemeasurable).mp hind
  have hsm_g_sub : StronglyMeasurable (fun p : ℝ × ℝ => g (p.1 - p.2)) :=
    hsm_g.comp_measurable (measurable_fst.sub measurable_snd)
  have hg_prod_int : Integrable (fun p : ℝ × ℝ => g (p.1 - p.2)) (volume.prod μ₂) := by
    refine ⟨hsm_g_sub.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hsm_g_sub.enorm.aemeasurable]
    have hinner : ∀ y : ℝ, ∫⁻ z, ‖g (z - y)‖ₑ ∂volume = ∫⁻ x, ‖g x‖ₑ ∂volume := fun y =>
      lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ) y
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    exact hg_int.2
  have hsm_G : StronglyMeasurable G := hsm_g_sub.integral_prod_right'
  have hG_int : Integrable G volume := hg_prod_int.integral_prod_left
  have hmap_sum : P.map (N₁ + N₂) = volume.withDensity (fun z => ENNReal.ofReal (F z)) := by
    ext A hA
    rw [Measure.map_apply (hN₁.add hN₂) hA, withDensity_apply _ hA]
    have hpre : (N₁ + N₂) ⁻¹' A = (fun ω => (N₁ ω, N₂ ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ A} := rfl
    have hA' : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ A} :=
      (measurable_fst.add measurable_snd) hA
    rw [hpre, ← Measure.map_apply (hN₁.prodMk hN₂) hA', hprod]
    rw [← lintegral_indicator_one hA',
      lintegral_prod_symm _ (measurable_one.indicator hA').aemeasurable]
    have hinner : ∀ y : ℝ,
        ∫⁻ x, ({p : ℝ × ℝ | p.1 + p.2 ∈ A}.indicator 1 (x, y)) ∂μ₁ =
        ∫⁻ z in A, ENNReal.ofReal (f (z - y)) ∂volume := by
      intro y
      have hm_ind : Measurable (fun x : ℝ =>
          {p : ℝ × ℝ | p.1 + p.2 ∈ A}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) :=
        (measurable_one.indicator hA').comp (measurable_id.prodMk measurable_const)
      rw [hAC₁.2.1, lintegral_withDensity_eq_lintegral_mul _ hcf.measurable.ennreal_ofReal hm_ind]
      calc ∫⁻ x, ENNReal.ofReal (f x) *
            {p : ℝ × ℝ | p.1 + p.2 ∈ A}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂volume
        _ = ∫⁻ z, ENNReal.ofReal (f (z - y)) *
            {p : ℝ × ℝ | p.1 + p.2 ∈ A}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z - y, y) ∂volume :=
            (lintegral_sub_right_eq_self _ y).symm
        _ = ∫⁻ z, A.indicator (fun z => ENNReal.ofReal (f (z - y))) z ∂volume := by
            congr 1; ext z
            by_cases hz : z ∈ A <;> simp [hz, sub_add_cancel]
        _ = ∫⁻ z in A, ENNReal.ofReal (f (z - y)) ∂volume := lintegral_indicator hA _
    simp_rw [hinner]
    have hmf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 - p.2))) :=
      (hcf.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    rw [← lintegral_prod_symm _ hmf.aemeasurable, lintegral_prod _ hmf.aemeasurable]
    refine setLIntegral_congr_fun hA fun z _ => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int_y z) (Eventually.of_forall fun y => hAC₁.1 _)]
  have hFTC : ∀ a b : ℝ, F b - F a = ∫ z in a..b, G z := by
    intro a b
    rcases le_total a b with hab | hba
    · rw [intervalIntegral.integral_of_le hab]
      have h_int_Ioc : Integrable (fun p : ℝ × ℝ => g (p.1 - p.2))
          ((volume.restrict (Set.Ioc a b)).prod μ₂) :=
        hg_prod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      have h1 : ∫ z in Set.Ioc a b, G z ∂volume =
          ∫ y, (∫ z in Set.Ioc a b, g (z - y) ∂volume) ∂μ₂ :=
        (integral_prod _ h_int_Ioc).symm.trans (integral_prod_symm _ h_int_Ioc)
      rw [h1]
      have h2 : ∀ y, ∫ z in Set.Ioc a b, g (z - y) ∂volume = f (b - y) - f (a - y) := by
        intro y
        rw [← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_comp_sub_right g y, ← hAC₁.2.2.2]
      simp_rw [h2]
      rw [integral_sub (hf_int_y b) (hf_int_y a)]
    · rw [intervalIntegral.integral_of_ge hba]
      have h_int_Ioc : Integrable (fun p : ℝ × ℝ => g (p.1 - p.2))
          ((volume.restrict (Set.Ioc b a)).prod μ₂) :=
        hg_prod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      have h1 : ∫ z in Set.Ioc b a, G z ∂volume =
          ∫ y, (∫ z in Set.Ioc b a, g (z - y) ∂volume) ∂μ₂ :=
        (integral_prod _ h_int_Ioc).symm.trans (integral_prod_symm _ h_int_Ioc)
      rw [h1]
      have h2 : ∀ y, ∫ z in Set.Ioc b a, g (z - y) ∂volume = f (a - y) - f (b - y) := by
        intro y
        rw [← intervalIntegral.integral_of_le hba,
          intervalIntegral.integral_comp_sub_right g y, ← hAC₁.2.2.2]
      simp_rw [h2]
      rw [integral_sub (hf_int_y a) (hf_int_y b), neg_sub]
  have hAC_sum : IsACDensity (P.map (N₁ + N₂)) F G :=
    ⟨hF_nonneg, hmap_sum, fun a b => hG_int.intervalIntegrable, hFTC⟩
  refine ⟨⟨F, G, hAC_sum⟩, ?_⟩
  set μS := P.map (N₁ + N₂)
  have : IsProbabilityMeasure μS := Measure.isProbabilityMeasure_map (hN₁.add hN₂).aemeasurable
  have hcF : Continuous F := isACDensity_continuous hAC_sum
  have hscore_sum_ae : (fun ω => score μS (N₁ ω + N₂ ω)) =ᵐ[P]
      (fun ω => G (N₁ ω + N₂ ω) / F (N₁ ω + N₂ ω)) := by
    have h1 := isACDensity_ae_of_volume_ae hAC_sum (isACDensity_score_ae_eq hAC_sum)
    exact ae_of_ae_map (hN₁.add hN₂).aemeasurable h1
  refine hscore_sum_ae.trans ?_
  have hsm_GF : StronglyMeasurable (fun z => G z / F z) := hsm_G.div hcF.stronglyMeasurable
  have hGF_int_μS : Integrable (fun z => G z / F z) μS := by
    rw [hAC_sum.2.1]
    refine (integrable_withDensity_iff hcF.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr ?_
    refine hG_int.congr ?_
    filter_upwards [isACDensity_ae_score_mul_eq hAC_sum] with z hz
    rw [ENNReal.toReal_ofReal (hAC_sum.1 z), hz]
  have hGF_int_P : Integrable (fun ω => G (N₁ ω + N₂ ω) / F (N₁ ω + N₂ ω)) P :=
    (integrable_map_measure hsm_GF.aestronglyMeasurable (hN₁.add hN₂).aemeasurable).mp hGF_int_μS
  refine ae_eq_condExp_of_forall_setIntegral_eq (hN₁.add hN₂).comap_le hρ
    (fun s _ _ => hGF_int_P.integrableOn) ?_ ?_
  · rintro s ⟨A, hA, rfl⟩ _
    have hLHS : ∫ ω in (N₁ + N₂) ⁻¹' A, G (N₁ ω + N₂ ω) / F (N₁ ω + N₂ ω) ∂P =
        ∫ z in A, G z ∂volume := by
      change ∫ ω in (N₁ + N₂) ⁻¹' A, (fun z => G z / F z) ((N₁ + N₂) ω) ∂P =
        ∫ z in A, G z ∂volume
      rw [← setIntegral_map hA hsm_GF.aestronglyMeasurable (hN₁.add hN₂).aemeasurable]
      change ∫ z in A, G z / F z ∂μS = ∫ z in A, G z ∂volume
      rw [hAC_sum.2.1, setIntegral_withDensity_ofReal hcF hAC_sum.1 hA]
      refine setIntegral_congr_ae hA ?_
      filter_upwards [isACDensity_ae_score_mul_eq hAC_sum] with z hz _
      rw [mul_comm, hz]
    have hRHS : ∫ ω in (N₁ + N₂) ⁻¹' A, score μ₁ (N₁ ω) ∂P = ∫ z in A, G z ∂volume := by
      have hscore₁_P : (fun ω => score μ₁ (N₁ ω)) =ᵐ[P] fun ω => g (N₁ ω) / f (N₁ ω) :=
        ae_of_ae_map hN₁.aemeasurable (isACDensity_ae_of_volume_ae hAC₁ (isACDensity_score_ae_eq hAC₁))
      rw [setIntegral_congr_ae ((hN₁.add hN₂) hA) (hscore₁_P.mono fun ω hω _ => hω)]
      have hpre : (N₁ + N₂) ⁻¹' A = (fun ω => (N₁ ω, N₂ ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ A} := rfl
      have hA' : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ A} :=
        (measurable_fst.add measurable_snd) hA
      have hsm_gf : StronglyMeasurable (fun p : ℝ × ℝ => g p.1 / f p.1) :=
        (hsm_g.div hcf.stronglyMeasurable).comp_measurable measurable_fst
      rw [hpre, ← setIntegral_map hA' hsm_gf.aestronglyMeasurable (hN₁.prodMk hN₂).aemeasurable,
        hprod]
      have hgf_int_μ₁ : Integrable (fun x => g x / f x) μ₁ :=
        hρ_map.congr (isACDensity_ae_of_volume_ae hAC₁ (isACDensity_score_ae_eq hAC₁))
      have hgf_prod_int : Integrable (fun p : ℝ × ℝ => g p.1 / f p.1) (μ₁.prod μ₂) :=
        hgf_int_μ₁.comp_fst μ₂
      rw [← integral_indicator hA', integral_prod_symm _ (hgf_prod_int.indicator hA')]
      have hinner : ∀ y : ℝ,
          ∫ x, ({p : ℝ × ℝ | p.1 + p.2 ∈ A}.indicator (fun p => g p.1 / f p.1) (x, y)) ∂μ₁ =
          ∫ z in A, g (z - y) ∂volume := by
        intro y
        have hAy : MeasurableSet {x : ℝ | x + y ∈ A} := (measurable_id.add_const y) hA
        have heq_ind : (fun x => {p : ℝ × ℝ | p.1 + p.2 ∈ A}.indicator (fun p => g p.1 / f p.1) (x, y)) =
            {x : ℝ | x + y ∈ A}.indicator (fun x => g x / f x) := by
          ext x; by_cases hx : x + y ∈ A <;> simp [hx]
        rw [heq_ind, integral_indicator hAy, hAC₁.2.1,
          setIntegral_withDensity_ofReal hcf hAC₁.1 hAy]
        have hcongr : ∫ x in {x : ℝ | x + y ∈ A}, f x * (g x / f x) ∂volume =
            ∫ x in {x : ℝ | x + y ∈ A}, g x ∂volume := by
          refine setIntegral_congr_ae hAy ?_
          filter_upwards [isACDensity_ae_score_mul_eq hAC₁] with x hx _
          rw [mul_comm, hx]
        rw [hcongr, ← integral_indicator hAy, ← integral_sub_right_eq_self _ y, ← integral_indicator hA]
        congr 1; ext z
        by_cases hz : z ∈ A <;> simp [hz]
      simp_rw [hinner]
      have h_int_A : Integrable (fun p : ℝ × ℝ => g (p.1 - p.2)) ((volume.restrict A).prod μ₂) :=
        hg_prod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      rw [← integral_prod_symm _ h_int_A, integral_prod _ h_int_A]
    rw [hLHS, hRHS]
  · exact (hsm_GF.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
