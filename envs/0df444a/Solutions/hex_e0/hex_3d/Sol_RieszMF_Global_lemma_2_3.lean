-- Prove2me | solution 1 for RieszMF.Global.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:43:46.744176+00:00
-- url     : https://prove2.me/submissions/d6ff5380-2305-42bb-83b4-ce5e835f3065

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting
open MeasureTheory Set Metric
open scoped ENNReal

namespace L23

lemma nontriv {d : ℕ} (hd : 1 ≤ d) : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

lemma ball_integral {d : ℕ} (hd : 1 ≤ d) {a R : ℝ} (ha : a < d) (hR : 0 < R) :
    ∫ z : EuclideanSpace ℝ (Fin d), (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖ =
      d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (R ^ ((d:ℝ) - a) / ((d:ℝ) - a)) := by
  have := nontriv hd
  rw [integral_fun_norm_addHaar volume]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  rw [mul_assoc]
  congr 2
  have h1 : ∫ y in Ioi (0:ℝ), y ^ (d - 1) * (Iio R).indicator (fun y : ℝ => y ^ (-a)) y
      = ∫ y in Ioi (0:ℝ), (Iio R).indicator (fun y : ℝ => y ^ (d - 1) * y ^ (-a)) y := by
    congr 1; ext y; rw [Set.indicator_mul_right]
  rw [h1, setIntegral_indicator measurableSet_Iio]
  have h2 : Ioi (0:ℝ) ∩ Iio R = Ioo 0 R := by ext; simp
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have h3 : ∫ y in (0:ℝ)..R, y ^ (d - 1) * y ^ (-a) = ∫ y in (0:ℝ)..R, y ^ ((d:ℝ) - 1 - a) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    have hy0 : 0 < y := hy.1
    rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
    congr 1
    rw [Nat.cast_sub hd]; push_cast; ring
  rw [h3, integral_rpow (Or.inl (by linarith))]
  have h4 : (d:ℝ) - 1 - a + 1 = d - a := by ring
  rw [h4, Real.zero_rpow (by linarith), sub_zero]

lemma ball_integrable {d : ℕ} (hd : 1 ≤ d) {a R : ℝ} (ha : a < d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖) := by
  have : (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖)
      = (ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun z => ‖z‖ ^ (-a)) := by
    ext z; simp [indicator, mem_ball_zero_iff]
  rw [this, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := a) (by rw [finrank_euclideanSpace_fin]; exact hd)
    (by rw [finrank_euclideanSpace_fin]; exact ha) ?_ (measurable_norm.pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The constant `d |B(0,1)| / (d - b)`. -/
noncomputable def Iconst (d : ℕ) (b : ℝ) : ℝ :=
  d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d:ℝ) - b)

lemma Iconst_nonneg {d : ℕ} {b : ℝ} (hb : b < d) : 0 ≤ Iconst d b :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (by linarith)

/-- `L^q` norm of the truncated kernel `|z|^{-a} 1_{|z| < R}`. -/
lemma eLpNorm_ball_kernel {d : ℕ} (hd : 1 ≤ d) {a qr R : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ qr)
    (haq : a * qr < d) (hR : 0 < R) :
    eLpNorm (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖)
      (ENNReal.ofReal qr) volume =
      ENNReal.ofReal ((Iconst d (a * qr) * R ^ ((d:ℝ) - a * qr)) ^ (1 / qr)) := by
  have hq0 : 0 < qr := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖(Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖‖ₑ ^ qr =
        ENNReal.ofReal ((Iio R).indicator (fun y : ℝ => y ^ (-(a * qr))) ‖z‖) := by
    intro z
    simp only [indicator, mem_Iio]
    split_ifs with h
    · rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    · simp [hq0]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (ball_integrable hd haq)
      (Filter.Eventually.of_forall fun z => by
        simp only [indicator]; split_ifs
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · exact le_refl _),
    ball_integral hd haq hR, ENNReal.ofReal_rpow_of_nonneg _ (by positivity)]
  · congr 2; unfold Iconst; ring
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (div_nonneg (Real.rpow_nonneg hR.le _) (by linarith))


/-- Hölder for a convolution against a translated kernel. -/
lemma holder_conv {d : ℕ} {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (hφ : AEStronglyMeasurable φ volume) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ‖f y‖ₑ * ‖φ (x - y)‖ₑ ≤ eLpNorm f p volume * eLpNorm φ q volume := by
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hφ' : AEStronglyMeasurable (fun y => φ (x - y)) volume :=
    hφ.comp_measurePreserving hmp
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := 1) hf hφ'
    (fun u v : ℝ => u * v) 1 (Filter.Eventually.of_forall fun y => by simp [norm_mul])
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  simp only [enorm_mul, ENNReal.coe_one, one_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  exact eLpNorm_comp_measurePreserving (g := φ) (f := fun y => x - y) hφ hmp


lemma ind_nonneg' {R a t : ℝ} (ht : 0 ≤ t) : 0 ≤ (Iio R).indicator (fun y : ℝ => y ^ (-a)) t := by
  simp only [indicator]; split_ifs
  · exact Real.rpow_nonneg ht _
  · exact le_refl _

lemma ind_meas {d : ℕ} {R a : ℝ} :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖) :=
  (Measurable.indicator (measurable_id.pow_const _) measurableSet_Iio).comp measurable_norm

/-- Near/far splitting of the Riesz-type kernel `|z|^{-a}` at radius `R`. -/
lemma main_lint {d : ℕ} (hd : 1 ≤ d) {a qr R : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    (hR : 0 < R) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) ≤
      eLpNorm f p volume * ENNReal.ofReal ((Iconst d (a * qr) * R ^ ((d:ℝ) - a * qr)) ^ (1 / qr))
        + eLpNorm f 1 volume * ENNReal.ofReal (R ^ (-a)) := by
  set ind : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => (Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖ with hind
  have hpt : ∀ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) ≤
      ‖f y‖ₑ * ‖ind (x - y)‖ₑ + ‖f y‖ₑ * ENNReal.ofReal (R ^ (-a)) := by
    intro y
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs (ind _),
      abs_of_nonneg (ind_nonneg' (norm_nonneg _)), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add
        (mul_nonneg (abs_nonneg _) (ind_nonneg' (norm_nonneg _)))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hR.le _)), ← mul_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simp only [hind, indicator, mem_Iio]
    split_ifs with h
    · linarith [Real.rpow_nonneg hR.le (-a)]
    · push Not at h
      rw [zero_add]
      exact Real.rpow_le_rpow_of_nonpos hR h (by linarith)
  calc ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a))
      ≤ ∫⁻ y, ‖f y‖ₑ * ‖ind (x - y)‖ₑ + ‖f y‖ₑ * ENNReal.ofReal (R ^ (-a)) := lintegral_mono hpt
    _ = (∫⁻ y, ‖f y‖ₑ * ‖ind (x - y)‖ₑ) + ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (R ^ (-a)) := by
        apply lintegral_add_left'
        exact hf.enorm.mul ((ind_meas.comp (measurable_const.sub measurable_id)).enorm.aemeasurable)
    _ ≤ eLpNorm f p volume * eLpNorm ind q volume
          + eLpNorm f 1 volume * ENNReal.ofReal (R ^ (-a)) := by
        gcongr
        · exact holder_conv hf ind_meas.aestronglyMeasurable x
        · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm]
    _ = _ := by
        rw [hq, hind, eLpNorm_ball_kernel hd ha.le hq1 haq hR]


lemma algebra_id {A B a d : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) :
    B * ((A / B) ^ (1 / d)) ^ (d - a) = A ^ (1 - a / d) * B ^ (a / d) ∧
    A * ((A / B) ^ (1 / d)) ^ (-a) = A ^ (1 - a / d) * B ^ (a / d) := by
  have hAB : 0 < A / B := div_pos hA hB
  rw [← Real.rpow_mul hAB.le, ← Real.rpow_mul hAB.le]
  have eA : A = Real.exp (Real.log A) := (Real.exp_log hA).symm
  have eB : B = Real.exp (Real.log B) := (Real.exp_log hB).symm
  simp only [Real.rpow_def_of_pos hAB, Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB,
    Real.log_div hA.ne' hB.ne']
  constructor
  · rw [show B * Real.exp ((Real.log A - Real.log B) * (1 / d * (d - a)))
        = Real.exp (Real.log B) * Real.exp ((Real.log A - Real.log B) * (1 / d * (d - a))) by
        rw [← eB]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  · rw [show A * Real.exp ((Real.log A - Real.log B) * (1 / d * -a))
        = Real.exp (Real.log A) * Real.exp ((Real.log A - Real.log B) * (1 / d * -a)) by
        rw [← eA]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring

lemma toReal_eLpNorm_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hf : MemLp f p volume) (h : (eLpNorm f p volume).toReal = 0) : f =ᵐ[volume] 0 := by
  have : eLpNorm f p volume = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 h with h' | h'
    · exact h'
    · exact absurd h' hf.eLpNorm_lt_top.ne
  exact (eLpNorm_eq_zero_iff hf.aestronglyMeasurable hp).1 this

/-- The optimized bound: `∫ |f(y)| |x-y|^{-a} dy ≤ C ‖f‖_1^{1-θ} ‖f‖_p^θ`, `θ = a q / d`. -/
lemma riesz_bound {d : ℕ} (hd : 1 ≤ d) {a qr : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr) (hp0 : p ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) ≤
      ENNReal.ofReal ((Iconst d (a * qr) ^ (1 / qr) + 1) *
        (eLpNorm f 1 volume).toReal ^ (1 - a / (d / qr)) *
        (eLpNorm f p volume).toReal ^ (a / (d / qr))) := by
  set A := (eLpNorm f 1 volume).toReal with hA
  set B := (eLpNorm f p volume).toReal with hB
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hq0 : 0 < qr := by linarith
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hI0 := Iconst_nonneg (d := d) haq
  by_cases hdeg : A = 0 ∨ B = 0
  · have hf0 : f =ᵐ[volume] 0 := by
      rcases hdeg with h | h
      · exact toReal_eLpNorm_eq_zero one_ne_zero hf1 h
      · exact toReal_eLpNorm_eq_zero hp0 hfp h
    have : ∫⁻ y, ENNReal.ofReal (|f y| * ‖x - y‖ ^ (-a)) = 0 := by
      rw [lintegral_eq_zero_iff' (by
        exact (ENNReal.measurable_ofReal.comp_aemeasurable
          (hf1.aestronglyMeasurable.aemeasurable.abs.mul
            ((measurable_const.sub measurable_id).norm.pow_const _).aemeasurable)))]
      filter_upwards [hf0] with y hy
      simp [hy]
    rw [this]; exact bot_le
  push Not at hdeg
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hdeg.1)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hdeg.2)
  set D : ℝ := d / qr with hD
  have hDpos : 0 < D := div_pos hdpos hq0
  set R : ℝ := (A / B) ^ (1 / D) with hR
  have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos hApos hBpos) _
  have h := main_lint (p := p) hd ha hq1 haq hRpos hq hf1.aestronglyMeasurable x
  refine h.trans (le_of_eq ?_)
  have hessB : eLpNorm f p volume = ENNReal.ofReal B := by
    rw [hB, ENNReal.ofReal_toReal hfp.eLpNorm_lt_top.ne]
  have hessA : eLpNorm f 1 volume = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_toReal hf1.eLpNorm_lt_top.ne]
  rw [hessA, hessB, ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hA0,
    ← ENNReal.ofReal_add (mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg hA0 (Real.rpow_nonneg hRpos.le _))]
  congr 1
  obtain ⟨e1, e2⟩ := algebra_id (a := a) hApos hBpos hDpos
  rw [Real.mul_rpow hI0 (Real.rpow_nonneg hRpos.le _), ← Real.rpow_mul hRpos.le]
  have hexp : ((d:ℝ) - a * qr) * (1 / qr) = D - a := by
    rw [hD]; field_simp
  rw [hexp]
  calc B * (Iconst d (a * qr) ^ (1 / qr) * R ^ (D - a)) + A * R ^ (-a)
      = Iconst d (a * qr) ^ (1 / qr) * (B * R ^ (D - a)) + A * R ^ (-a) := by ring
    _ = _ := by rw [hR, e1, e2]; ring


lemma riesz_integrable {d : ℕ} (hd : 1 ≤ d) {a qr : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr) (hp0 : p ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => f y / ‖x - y‖ ^ a) volume := by
  refine ⟨(hf1.aestronglyMeasurable.aemeasurable.div
    ((measurable_const.sub measurable_id).norm.pow_const _).aemeasurable).aestronglyMeasurable, ?_⟩
  have h := riesz_bound (p := p) hd ha hq1 haq hq hp0 hf1 hfp x
  refine lt_of_le_of_lt ?_ (h.trans_lt ENNReal.ofReal_lt_top)
  apply lintegral_mono
  intro y
  dsimp only
  rw [Real.enorm_eq_ofReal_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]

lemma riesz_cont {d : ℕ} (hd : 1 ≤ d) {a qr : ℝ} (ha : 0 < a) (hq1 : 1 ≤ qr) (haq : a * qr < d)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hq : q = ENNReal.ofReal qr) (hp0 : p ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : MemLp f 1 volume) (hfp : MemLp f p volume) :
    Continuous (fun x => ∫ y, f y / ‖x - y‖ ^ a) := by
  have hq0 : 0 < qr := by linarith
  set B := (eLpNorm f p volume).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hI0 := Iconst_nonneg (d := d) haq
  set eps : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with heps
  have heps0 : ∀ n, 0 < eps n := fun n => by simp only [heps]; positivity
  set G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x => ∫ y, f y * (max ‖x - y‖ (eps n)) ^ (-a) with hG
  -- each G n is continuous
  have hGc : ∀ n, Continuous (G n) := by
    intro n
    apply continuous_of_dominated (bound := fun y => |f y| * (eps n) ^ (-a))
    · intro x
      exact hf1.aestronglyMeasurable.mul
        (((measurable_const.sub measurable_id).norm.max measurable_const).pow_const _).aestronglyMeasurable
    · intro x
      filter_upwards with y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ((heps0 n).le.trans (le_max_right _ _)) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (heps0 n) (le_max_right _ _)
        (by linarith : -a ≤ 0)) (abs_nonneg _)
    · exact (memLp_one_iff_integrable.1 hf1).abs.mul_const _
    · filter_upwards with y
      apply Continuous.mul continuous_const
      apply Continuous.rpow_const ((continuous_id.sub continuous_const).norm.max continuous_const)
      intro x; left; exact ((heps0 n).trans_le (le_max_right _ _)).ne'
  -- uniform error bound
  have herr : ∀ n x, |(∫ y, f y / ‖x - y‖ ^ a) - G n x| ≤
      B * (Iconst d (a * qr) * (eps n) ^ ((d:ℝ) - a * qr)) ^ (1 / qr) := by
    intro n x
    have hint1 := riesz_integrable (p := p) hd ha hq1 haq hq hp0 hf1 hfp x
    have hint2 : Integrable (fun y => f y * (max ‖x - y‖ (eps n)) ^ (-a)) volume := by
      refine Integrable.mono' ((memLp_one_iff_integrable.1 hf1).abs.mul_const ((eps n) ^ (-a))) ?_ ?_
      · exact hf1.aestronglyMeasurable.mul
          (((measurable_const.sub measurable_id).norm.max measurable_const).pow_const _).aestronglyMeasurable
      · filter_upwards with y
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg ((heps0 n).le.trans (le_max_right _ _)) _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (heps0 n) (le_max_right _ _)
          (by linarith : -a ≤ 0)) (abs_nonneg _)
    simp only [hG]
    rw [← integral_sub hint1 hint2]
    set ind : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z => (Iio (eps n)).indicator (fun t : ℝ => t ^ (-a)) ‖z‖ with hind
    have hnull : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), y ≠ x := by
      have := nontriv hd
      rw [ae_iff]; simp
    have hpt : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a)‖ ≤ ‖f y‖ * ‖ind (x - y)‖ := by
      filter_upwards [hnull] with y hy
      have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
      rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), ← mul_sub, norm_mul]
      gcongr
      simp only [hind, indicator, mem_Iio]
      split_ifs with h
      · rw [max_eq_right h.le, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have h1 : 0 ≤ (eps n) ^ (-a) := Real.rpow_nonneg (heps0 n).le _
        have h2 : (eps n) ^ (-a) ≤ ‖x - y‖ ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos hz h.le (by linarith)
        rw [abs_le]; constructor <;> linarith
      · push Not at h
        simp [max_eq_left h]
    calc |∫ y, (f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a))|
        = ‖∫ y, (f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a))‖ := (Real.norm_eq_abs _).symm
      _ ≤ (∫⁻ y, ENNReal.ofReal ‖f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a)‖).toReal :=
          norm_integral_le_lintegral_norm _
      _ ≤ (eLpNorm f p volume * eLpNorm ind q volume).toReal := by
          apply ENNReal.toReal_mono
          · exact ENNReal.mul_ne_top hfp.eLpNorm_lt_top.ne (by
              rw [hq, eLpNorm_ball_kernel hd ha.le hq1 haq (heps0 n)]; exact ENNReal.ofReal_ne_top)
          calc ∫⁻ y, ENNReal.ofReal ‖f y / ‖x - y‖ ^ a - f y * (max ‖x - y‖ (eps n)) ^ (-a)‖
              ≤ ∫⁻ y, ‖f y‖ₑ * ‖ind (x - y)‖ₑ := by
                apply lintegral_mono_ae
                filter_upwards [hpt] with y hy
                rw [← enorm_mul, ← ofReal_norm_eq_enorm]
                exact ENNReal.ofReal_le_ofReal (by rw [norm_mul]; exact hy)
            _ ≤ _ := holder_conv hf1.aestronglyMeasurable ind_meas.aestronglyMeasurable x
      _ = B * (Iconst d (a * qr) * (eps n) ^ ((d:ℝ) - a * qr)) ^ (1 / qr) := by
          rw [hq, hind, eLpNorm_ball_kernel hd ha.le hq1 haq (heps0 n), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg hI0
              (Real.rpow_nonneg (heps0 n).le _)) _)]
  -- the error tends to zero
  have hlim : Filter.Tendsto (fun n => B * (Iconst d (a * qr) * (eps n) ^ ((d:ℝ) - a * qr)) ^ (1 / qr))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto eps Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n => (eps n) ^ ((d:ℝ) - a * qr)) Filter.atTop (nhds 0) := by
      have := h1.rpow_const (p := (d:ℝ) - a * qr) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    have h3 := (h2.const_mul (Iconst d (a * qr))).rpow_const (p := 1 / qr) (Or.inr (by positivity))
    rw [mul_zero, Real.zero_rpow (by positivity)] at h3
    have h4 := h3.const_mul B
    rwa [mul_zero] at h4
  have hU : TendstoUniformly G (fun x => ∫ y, f y / ‖x - y‖ ^ a) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn x
    rw [Real.dist_eq]
    exact (herr n x).trans_lt hn
  exact hU.continuous (Filter.Frequently.of_forall hGc)

end L23

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

theorem solution :
    ∀ (d : ℕ) (s : ℝ), 1 ≤ d → 0 < s → s < (d : ℝ) →
    ∀ p : ℝ≥0∞, ENNReal.ofReal ((d : ℝ) / s) < p →
    ∃ C : ℝ,
    ∀ f : RieszMF.Linear.E d → ℝ, MemLp f 1 volume → MemLp f p volume →
      Continuous (RieszMF.Linear.rieszPot d s f) ∧
      ∀ x : RieszMF.Linear.E d, |RieszMF.Linear.rieszPot d s f x| ≤
        C * (eLpNorm f 1 volume).toReal ^ (1 - ((d : ℝ) - s) / ((d : ℝ) * (1 - p⁻¹.toReal))) *
          (eLpNorm f p volume).toReal ^ (((d : ℝ) - s) / ((d : ℝ) * (1 - p⁻¹.toReal))) := by
  intro d s hd hs hsd p hp
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  -- facts about p
  have hds : 1 < (d:ℝ) / s := by rw [one_lt_div hs]; exact hsd
  have hp1 : 1 < p := lt_of_le_of_lt (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hds.le) hp
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hpinv : p⁻¹.toReal < s / d := by
    by_cases htop : p = ⊤
    · subst htop; simp; positivity
    · have h1 : (d:ℝ) / s < p.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).1 hp
      rw [ENNReal.toReal_inv]
      have hpt : 0 < p.toReal := lt_trans (by positivity) h1
      rw [inv_lt_comm₀ hpt (by positivity), inv_div]; exact h1
  have hpinv0 : 0 ≤ p⁻¹.toReal := ENNReal.toReal_nonneg
  set u : ℝ := 1 - p⁻¹.toReal with hu
  have hsd' : s / d < 1 := by rw [div_lt_one hdpos]; exact hsd
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  set qr : ℝ := 1 / u with hqr
  have hq1 : 1 ≤ qr := by rw [hqr, le_div_iff₀ hu0]; linarith
  set a : ℝ := (d:ℝ) - s with ha
  have ha0 : 0 < a := by linarith
  have haq : a * qr < d := by
    rw [hqr, mul_one_div, div_lt_iff₀ hu0, hu]
    have : (d:ℝ) * p⁻¹.toReal < s := by
      have := mul_lt_mul_of_pos_left hpinv hdpos
      rwa [mul_div_cancel₀ _ hdpos.ne'] at this
    linarith
  set q : ℝ≥0∞ := ENNReal.ofReal qr with hq
  have hpq : ENNReal.HolderConjugate p q := by
    rw [ENNReal.holderConjugate_iff, hq, hqr, ← ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ) < 1 / u)]
    rw [one_div, inv_inv]
    have hpinv_ne : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hp0
    rw [← ENNReal.ofReal_toReal hpinv_ne, ← ENNReal.ofReal_add hpinv0 hu0.le, hu]
    simp
  have hθ : a / ((d:ℝ) / qr) = ((d:ℝ) - s) / ((d:ℝ) * (1 - p⁻¹.toReal)) := by
    rw [hqr, ha, hu]; field_simp
  refine ⟨|RieszMF.Linear.rieszConst d s| * (L23.Iconst d (a * qr) ^ (1 / qr) + 1), ?_⟩
  intro f hf1 hfp
  constructor
  · unfold RieszMF.Linear.rieszPot
    exact continuous_const.mul (L23.riesz_cont (p := p) hd ha0 hq1 haq hq hp0 hf1 hfp)
  · intro x
    unfold RieszMF.Linear.rieszPot
    rw [abs_mul, ← hθ, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← mul_assoc]
    have hb := L23.riesz_bound (p := p) hd ha0 hq1 haq hq hp0 hf1 hfp x
    refine (le_of_eq (Real.norm_eq_abs _).symm).trans ((norm_integral_le_lintegral_norm _).trans ?_)
    apply ENNReal.toReal_le_of_le_ofReal
    · have := L23.Iconst_nonneg (d := d) haq
      positivity
    refine le_trans (le_of_eq ?_) hb
    congr 1; ext y
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
