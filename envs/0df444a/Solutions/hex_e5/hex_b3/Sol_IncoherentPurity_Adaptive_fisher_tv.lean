-- Prove2me | solution 1 for IncoherentPurity.Adaptive.fisher_tv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:08:37.017534+00:00
-- url     : https://prove2.me/submissions/e1fe242c-390b-49bf-8083-2a0be93b1fdf

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

theorem aux_fisher_tv_tv_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u v : Ω → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hu1 : ∫⁻ x, ENNReal.ofReal (u x) ∂μ = 1) (hv1 : ∫⁻ x, ENNReal.ofReal (v x) ∂μ = 1) :
    totalVariation (μ.withDensity (fun x => ENNReal.ofReal (u x)))
      (μ.withDensity (fun x => ENNReal.ofReal (v x))) ≤
      (1/2 : ℝ≥0∞) * ∫⁻ x, ‖v x - u x‖ₑ ∂μ := by
  set X := ∫⁻ x, ENNReal.ofReal (u x - v x) ∂μ with hX
  set Y := ∫⁻ x, ENNReal.ofReal (v x - u x) ∂μ with hY
  have hmu : Measurable fun x => ENNReal.ofReal (u x) := ENNReal.measurable_ofReal.comp hu
  have hmv : Measurable fun x => ENNReal.ofReal (v x) := ENNReal.measurable_ofReal.comp hv
  have hpt : ∀ x, ENNReal.ofReal (u x) + ENNReal.ofReal (v x - u x)
      = ENNReal.ofReal (v x) + ENNReal.ofReal (u x - v x) := by
    intro x
    rcases le_total (u x) (v x) with h | h
    · rw [ENNReal.ofReal_of_nonpos (by linarith : u x - v x ≤ 0), add_zero,
        ← ENNReal.ofReal_add (hu0 x) (by linarith)]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (by linarith : v x - u x ≤ 0), add_zero,
        ← ENNReal.ofReal_add (hv0 x) (by linarith)]
      congr 1; ring
  have hXY : X = Y := by
    have h1 : ∫⁻ x, (ENNReal.ofReal (u x) + ENNReal.ofReal (v x - u x)) ∂μ
        = ∫⁻ x, (ENNReal.ofReal (v x) + ENNReal.ofReal (u x - v x)) ∂μ := by
      simp_rw [hpt]
    rw [lintegral_add_left hmu, lintegral_add_left hmv, hu1, hv1] at h1
    exact ((ENNReal.add_right_inj ENNReal.one_ne_top).1 h1).symm
  have hsum : X + Y = ∫⁻ x, ‖v x - u x‖ₑ ∂μ := by
    rw [hX, hY, ← lintegral_add_left (show Measurable fun x => ENNReal.ofReal (u x - v x) from
      ENNReal.measurable_ofReal.comp (hu.sub hv))]
    congr 1; funext x
    rw [Real.enorm_eq_ofReal_abs]
    rcases le_total (u x) (v x) with h | h
    · rw [ENNReal.ofReal_of_nonpos (by linarith : u x - v x ≤ 0), zero_add,
        abs_of_nonneg (by linarith)]
    · rw [ENNReal.ofReal_of_nonpos (by linarith : v x - u x ≤ 0), add_zero,
        abs_of_nonpos (by linarith)]; congr 1; ring
  have hhalf : X = (1/2 : ℝ≥0∞) * ∫⁻ x, ‖v x - u x‖ₑ ∂μ := by
    rw [← hsum, ← hXY, ← two_mul, ← mul_assoc]
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have key : ∀ (A : Set Ω), MeasurableSet A → ∀ (f g : Ω → ℝ), Measurable f → Measurable g →
      ∫⁻ x in A, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x in A, ENNReal.ofReal (g x) ∂μ
        + ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ := by
    intro A hA f g hf hg
    calc ∫⁻ x in A, ENNReal.ofReal (f x) ∂μ
        ≤ ∫⁻ x in A, (ENNReal.ofReal (g x) + ENNReal.ofReal (f x - g x)) ∂μ := by
          refine lintegral_mono fun x => ?_
          calc ENNReal.ofReal (f x) = ENNReal.ofReal (g x + (f x - g x)) := by ring_nf
            _ ≤ _ := ENNReal.ofReal_add_le
      _ = ∫⁻ x in A, ENNReal.ofReal (g x) ∂μ + ∫⁻ x in A, ENNReal.ofReal (f x - g x) ∂μ :=
          lintegral_add_left (ENNReal.measurable_ofReal.comp hg) _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  unfold totalVariation
  refine iSup_le fun A => ?_
  rw [withDensity_apply _ A.2, withDensity_apply _ A.2]
  refine max_le ?_ ?_
  · rw [tsub_le_iff_left, ← hhalf]; exact key A.1 A.2 u v hu hv
  · rw [tsub_le_iff_left, ← hhalf, hXY]; exact key A.1 A.2 v u hv hu

/-- measurable surrogate for `‖∂ₜ p t x‖ₑ` -/
def aux_fisher_tv_g {Ω : Type*} (p : ℝ → Ω → ℝ) (z : ℝ × Ω) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ => ‖((n:ℝ) + 1) * (p (z.1 + 1 / ((n:ℝ) + 1)) z.2 - p z.1 z.2)‖ₑ)
    Filter.atTop

theorem aux_fisher_tv_g_meas {Ω : Type*} [MeasurableSpace Ω] (p : ℝ → Ω → ℝ)
    (hp : Measurable (fun z : ℝ × Ω => p z.1 z.2)) : Measurable (aux_fisher_tv_g p) := by
  unfold aux_fisher_tv_g
  refine Measurable.liminf fun n => ?_
  refine Measurable.enorm (measurable_const.mul ?_)
  refine Measurable.sub ?_ hp
  exact hp.comp ((measurable_fst.add_const _).prodMk measurable_snd)

theorem aux_fisher_tv_g_eq {Ω : Type*} (p : ℝ → Ω → ℝ) (s : ℝ) (x : Ω) (d : ℝ)
    (h : HasDerivAt (fun t => p t x) d s) : aux_fisher_tv_g p (s, x) = ‖d‖ₑ := by
  unfold aux_fisher_tv_g
  refine Filter.Tendsto.liminf_eq ?_
  have h1 := hasDerivAt_iff_tendsto_slope.1 h
  have h2 : Filter.Tendsto (fun n : ℕ => s + 1 / ((n:ℝ) + 1)) Filter.atTop (nhdsWithin s {s}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]; positivity
  have h3 := (h1.comp h2).enorm
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel_left]
  congr 2
  field_simp

theorem aux_fisher_tv_ftc (f : ℝ → ℝ) {Ω : Type*} (p : ℝ → Ω → ℝ) (x : Ω) (a b : ℝ)
    (hfp : ∀ t, f t = p t x)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ‖f b - f a‖ₑ ≤ ∫⁻ s in Set.uIcc a b, aux_fisher_tv_g p (s, x) := by
  rw [← hf.integral_deriv_eq_sub, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc,
    ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono_set Set.uIoc_subset_uIcc).trans (le_of_eq ?_)
  refine setLIntegral_congr_fun_ae measurableSet_uIcc ?_
  filter_upwards [hf.ae_differentiableAt] with s hs hsI
  have hd := (hs hsI).hasDerivAt
  have hfp' : f = fun t => p t x := funext hfp
  subst hfp'
  rw [aux_fisher_tv_g_eq p s x _ hd]

theorem aux_fisher_tv_pointwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : ℝ}
    (F : DensityFamily Ω μ a b) (s : ℝ) (x : Ω)
    (hd : DifferentiableAt ℝ (fun t => F.density t x) s) :
    aux_fisher_tv_g F.density (s, x) =
        ENNReal.ofReal (F.density s x) * (aux_fisher_tv_g F.density (s, x) / ENNReal.ofReal (F.density s x)) ∧
      ENNReal.ofReal (F.density s x) * ENNReal.ofReal ((densityScore F s x)^2) =
        ENNReal.ofReal (F.density s x) *
          (aux_fisher_tv_g F.density (s, x) / ENNReal.ofReal (F.density s x)) ^ 2 := by
  rw [aux_fisher_tv_g_eq _ s x _ hd.hasDerivAt]
  rcases (F.nonnegative s x).eq_or_lt with h0 | hpos
  · have hmin : IsLocalMin (fun t => F.density t x) s :=
      Filter.Eventually.of_forall fun t => by simp only; rw [← h0]; exact F.nonnegative t x
    rw [hmin.deriv_eq_zero, ← h0]
    simp
  · have hlog : HasDerivAt (fun t => Real.log (F.density t x))
        (deriv (fun t => F.density t x) s / F.density s x) s :=
      hd.hasDerivAt.log hpos.ne'
    have hS : densityScore F s x = deriv (fun t => F.density t x) s / F.density s x := hlog.deriv
    have hne : ENNReal.ofReal (F.density s x) ≠ 0 := by simpa using hpos
    refine ⟨(ENNReal.mul_div_cancel hne ENNReal.ofReal_ne_top).symm, ?_⟩
    congr 1
    rw [hS, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_pow
      (by positivity), div_pow, div_pow, sq_abs]

theorem aux_fisher_tv_slice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : ℝ}
    (F : DensityFamily Ω μ a b) (s : ℝ) (hs : s ∈ Set.uIcc a b) :
    ∫⁻ x, aux_fisher_tv_g F.density (s, x) ∂μ ≤ densityFisher F s ^ (1/2 : ℝ) := by
  set q : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (F.density s x) with hq
  set h : Ω → ℝ≥0∞ := fun x => aux_fisher_tv_g F.density (s, x) / q x with hh
  have hgm := aux_fisher_tv_g_meas F.density F.measurable
  have hqm : Measurable q :=
    ENNReal.measurable_ofReal.comp (F.measurable.comp (measurable_const.prodMk measurable_id))
  have hhm : Measurable h := (hgm.comp (measurable_const.prodMk measurable_id)).div hqm
  have hP : IsProbabilityMeasure (densityLaw F s) := by
    constructor
    rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact F.normalized s hs
  have hpw := F.differentiable s hs
  have e1 : ∫⁻ x, aux_fisher_tv_g F.density (s, x) ∂μ = ∫⁻ x, h x ∂densityLaw F s := by
    rw [densityLaw, lintegral_withDensity_eq_lintegral_mul _ hqm hhm]
    refine lintegral_congr_ae ?_
    filter_upwards [hpw] with x hx
    exact (aux_fisher_tv_pointwise F s x hx).1
  have e2 : densityFisher F s = ∫⁻ x, h x ^ (2:ℝ) ∂densityLaw F s := by
    rw [densityFisher, densityLaw,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hqm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      lintegral_withDensity_eq_lintegral_mul _ hqm (hhm.pow_const _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hpw] with x hx
    simp only [Pi.mul_apply, ENNReal.rpow_two]
    exact (aux_fisher_tv_pointwise F s x hx).2
  rw [e1, e2]
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq (densityLaw F s) Real.HolderConjugate.two_two
    hhm.aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
  simpa using this

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : ℝ)
    (F : DensityFamily Ω μ a b) (hI : ∀ s ∈ Set.uIcc a b, densityFisher F s < ⊤) :
  totalVariation (densityLaw F a) (densityLaw F b) ≤
    (1/2 : ℝ≥0∞) * ∫⁻ s in Set.uIcc a b, (densityFisher F s) ^ (1/2 : ℝ) := by
  have hm : ∀ s, Measurable (F.density s) := fun s =>
    F.measurable.comp (measurable_const.prodMk measurable_id)
  refine (aux_fisher_tv_tv_le μ (F.density a) (F.density b) (hm a) (hm b)
    (F.nonnegative a) (F.nonnegative b) (F.normalized a Set.left_mem_uIcc)
    (F.normalized b Set.right_mem_uIcc)).trans ?_
  gcongr
  have hint : ∀ s ∈ Set.uIcc a b, Integrable (F.density s) μ := fun s hs =>
    ⟨(hm s).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (F.nonnegative s))).2 (by rw [F.normalized s hs]; simp)⟩
  have hdiff : Integrable (fun x => F.density b x - F.density a x) μ :=
    (hint b Set.right_mem_uIcc).sub (hint a Set.left_mem_uIcc)
  have hfs := hdiff.aefinStronglyMeasurable
  set t := hfs.sigmaFiniteSet
  have ht : MeasurableSet t := hfs.measurableSet
  have hgm := aux_fisher_tv_g_meas F.density F.measurable
  have hcompl : ∫⁻ x in tᶜ, ‖F.density b x - F.density a x‖ₑ ∂μ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hfs.ae_eq_zero_compl] with x hx
    simp only [Pi.zero_apply] at hx
    simp [hx]
  calc ∫⁻ x, ‖F.density b x - F.density a x‖ₑ ∂μ
      = ∫⁻ x in t, ‖F.density b x - F.density a x‖ₑ ∂μ := by
        rw [← lintegral_add_compl _ ht, hcompl, add_zero]
    _ ≤ ∫⁻ x in t, (∫⁻ s in Set.uIcc a b, aux_fisher_tv_g F.density (s, x)) ∂μ := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [F.absolutelyContinuous] with x hx
        exact aux_fisher_tv_ftc _ F.density x a b (fun _ => rfl) hx
    _ = ∫⁻ s in Set.uIcc a b, ∫⁻ x in t, aux_fisher_tv_g F.density (s, x) ∂μ :=
        lintegral_lintegral_swap (f := fun x s => aux_fisher_tv_g F.density (s, x))
          ((hgm.comp measurable_swap).aemeasurable)
    _ ≤ ∫⁻ s in Set.uIcc a b, ∫⁻ x, aux_fisher_tv_g F.density (s, x) ∂μ :=
        lintegral_mono fun s => lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ s in Set.uIcc a b, densityFisher F s ^ (1/2 : ℝ) :=
        setLIntegral_mono' measurableSet_uIcc fun s hs => aux_fisher_tv_slice F s hs
