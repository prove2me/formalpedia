-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.chord_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:21:35.227477+00:00
-- url     : https://prove2.me/submissions/6963c5fe-5061-4ce4-9d8b-6826f7788927

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory ProbabilityTheory HitRunGaps.Spectral SmithHitAndRun.RandomDir
open scoped ENNReal
noncomputable section

namespace KVAux_chord_lemma

variable {n : ℕ}

lemma lineLength_add (K : Set (Space n)) (x θ : Space n) (s : ℝ) :
    lineLength K (x + s • θ) θ = lineLength K x θ := by
  unfold lineLength
  have : {t : ℝ | x + s • θ + t • θ ∈ K} = (fun t => t + s) ⁻¹' {t : ℝ | x + t • θ ∈ K} := by
    ext t; simp [add_smul, add_assoc, add_comm (s • θ)]
  rw [this, measure_preimage_add_right]

lemma lineLength_lt_top {K : Set (Space n)} (hbdd : Bornology.IsBounded K)
    (x : Space n) {θ : Space n} (hθ : ‖θ‖ = 1) : lineLength K x θ < ⊤ := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  apply Bornology.IsBounded.measure_lt_top
  refine (Metric.isBounded_closedBall (x := (0:ℝ)) (r := R + ‖x‖)).subset ?_
  intro t ht
  have h1 := hR ht
  simp only [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  have : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
    have := norm_sub_le (x + t • θ) x
    simpa using this
  rw [norm_smul, hθ, mul_one] at this
  simpa [Real.norm_eq_abs] using (by linarith : ‖t‖ ≤ R + ‖x‖)

lemma lineLength_pos {K : Set (Space n)} (hopen : IsOpen K) {x : Space n} (hx : x ∈ K)
    (θ : Space n) : 0 < lineLength K x θ := by
  apply IsOpen.measure_pos
  · exact hopen.preimage (by fun_prop)
  · exact ⟨0, by simpa using hx⟩

lemma measurableSet_line {K : Set (Space n)} (hK : MeasurableSet K) (x θ : Space n) :
    MeasurableSet {t : ℝ | x + t • θ ∈ K} :=
  (by fun_prop : Measurable fun t : ℝ => x + t • θ) hK

lemma lineUniform_univ {K : Set (Space n)} (x θ : Space n) :
    lineUniform K x θ Set.univ = (lineLength K x θ)⁻¹ * lineLength K x θ := by
  rw [lineUniform, Measure.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  rfl

lemma lineUniform_univ_le {K : Set (Space n)} (hK : MeasurableSet K) (x θ : Space n) :
    lineUniform K x θ Set.univ ≤ 1 := by
  rw [lineUniform_univ]
  exact ENNReal.inv_mul_le_one _

lemma lineUniform_univ_eq {K : Set (Space n)} (hK : MeasurableSet K) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) {x : Space n} (hx : x ∈ K) {θ : Space n} (hθ : ‖θ‖ = 1) :
    lineUniform K x θ Set.univ = 1 := by
  rw [lineUniform_univ]
  exact ENNReal.inv_mul_cancel (lineLength_pos hopen hx θ).ne' (lineLength_lt_top hbdd x hθ).ne

lemma lintegral_lineUniform (K : Set (Space n)) (x θ : Space n) {h : Space n → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y ∂lineUniform K x θ =
      (lineLength K x θ)⁻¹ * ∫⁻ t in {t : ℝ | x + t • θ ∈ K}, h (x + t • θ) := by
  rw [lineUniform, lintegral_smul_measure, lintegral_map hh (by fun_prop), smul_eq_mul]

lemma integral_lineUniform (K : Set (Space n)) (x θ : Space n) {h : Space n → ℝ}
    (hh : Continuous h) :
    ∫ y, h y ∂lineUniform K x θ =
      ((lineLength K x θ)⁻¹).toReal * ∫ t in {t : ℝ | x + t • θ ∈ K}, h (x + t • θ) := by
  rw [lineUniform, integral_smul_measure, smul_eq_mul]
  congr 1
  exact integral_map (by fun_prop : Measurable fun t : ℝ => x + t • θ).aemeasurable
    hh.aestronglyMeasurable

/-- The chord kernel in direction θ. -/
def chordKernel (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    ProbabilityTheory.Kernel (Space n) (Space n) :=
  (lineKernel K hK).comap (fun x => (x, θ)) (by fun_prop)

lemma chordKernel_apply (K : Set (Space n)) (hK : MeasurableSet K) (θ x : Space n) :
    chordKernel K hK θ x = lineUniform K x θ := rfl

instance (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    ProbabilityTheory.IsFiniteKernel (chordKernel K hK θ) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => lineUniform_univ_le hK x θ⟩⟩


lemma measurable_lineLength (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    Measurable fun x : Space n => lineLength K x θ := by
  have hS : MeasurableSet {p : Space n × ℝ | p.1 + p.2 • θ ∈ K} :=
    (by fun_prop : Measurable fun p : Space n × ℝ => p.1 + p.2 • θ) hK
  exact measurable_measure_prodMk_left hS

lemma volume_pos_lt_top {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) : 0 < volume K ∧ volume K < ⊤ :=
  ⟨hopen.measure_pos volume hne, hbdd.measure_lt_top⟩

lemma isProb_uniform {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) : IsProbabilityMeasure (uniform K) := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul]
  obtain ⟨h1, h2⟩ := volume_pos_lt_top hopen hbdd hne
  exact ENNReal.inv_mul_cancel h1.ne' h2.ne

instance isFinite_uniform (K : Set (Space n)) : IsFiniteMeasure (uniform K) := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

lemma uniform_compl (K : Set (Space n)) (hK : MeasurableSet K) : uniform K Kᶜ = 0 := by
  rw [uniform, Measure.smul_apply, Measure.restrict_apply hK.compl]
  simp

lemma ae_uniform_mem (K : Set (Space n)) (hK : MeasurableSet K) : ∀ᵐ x ∂uniform K, x ∈ K := by
  rw [ae_iff]
  exact uniform_compl K hK

/-- The density on `ℝ × Space n` describing `π ⊗ P_θ` in shear coordinates. -/
def W (K : Set (Space n)) (θ : Space n) (q : ℝ × Space n) : ℝ≥0∞ :=
  (volume K)⁻¹ * K.indicator 1 q.2 * K.indicator 1 (q.2 + q.1 • θ) * (lineLength K q.2 θ)⁻¹

lemma measurable_W (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    Measurable (W K θ) := by
  unfold W
  have h1 : Measurable fun q : ℝ × Space n => K.indicator (1 : Space n → ℝ≥0∞) q.2 :=
    (measurable_const.indicator hK).comp measurable_snd
  have h2 : Measurable fun q : ℝ × Space n => K.indicator (1 : Space n → ℝ≥0∞) (q.2 + q.1 • θ) :=
    (measurable_const.indicator hK).comp (by fun_prop)
  have h3 : Measurable fun q : ℝ × Space n => (lineLength K q.2 θ)⁻¹ :=
    ((measurable_lineLength K hK θ).comp measurable_snd).inv
  exact ((measurable_const.mul h1).mul h2).mul h3

lemma lintegral_compProd_eq (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n)
    {H : Space n × Space n → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H p ∂(uniform K ⊗ₘ chordKernel K hK θ) =
      ∫⁻ q : ℝ × Space n, W K θ q * H (q.2, q.2 + q.1 • θ) := by
  rw [Measure.lintegral_compProd hH]
  rw [Measure.volume_eq_prod, lintegral_prod_symm (fun q : ℝ × Space n => W K θ q * H (q.2, q.2 + q.1 • θ))
    (((measurable_W K hK θ).mul (hH.comp (by fun_prop))).aemeasurable)]
  rw [uniform, lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator hK,
    ← lintegral_const_mul _ ((Measurable.lintegral_kernel_prod_right' hH).indicator hK)]
  apply lintegral_congr
  intro x
  simp only [chordKernel_apply]
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, lintegral_lineUniform K x θ (h := fun y => H (x, y)) (hH.comp (by fun_prop)),
      ← lintegral_indicator (measurableSet_line hK x θ), ← lintegral_const_mul,
      ← lintegral_const_mul]
    · apply lintegral_congr
      intro t
      by_cases ht : x + t • θ ∈ K
      · simp [W, hx, ht, Set.indicator_of_mem, mul_assoc]
      · have ht' : t ∉ {t : ℝ | x + t • θ ∈ K} := ht
        simp [W, ht, Set.indicator_of_notMem ht']
    · exact measurable_const.mul
        ((hH.comp (by fun_prop)).indicator (measurableSet_line hK x θ))
    · exact (hH.comp (by fun_prop)).indicator (measurableSet_line hK x θ)
  · simp [W, hx]


lemma shear_mp (θ : Space n) :
    MeasurePreserving (fun q : ℝ × Space n => (-q.1, q.2 + q.1 • θ))
      (volume : Measure (ℝ × Space n)) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).skew_product
    (g := fun t (x : Space n) => x + t • θ) (by fun_prop)
    (Filter.Eventually.of_forall fun t => map_add_right_eq_self _ _)

lemma W_shear (K : Set (Space n)) (θ : Space n) (q : ℝ × Space n) :
    W K θ (-q.1, q.2 + q.1 • θ) = W K θ q := by
  unfold W
  simp only
  rw [lineLength_add, neg_smul, add_neg_cancel_right]
  ring

lemma lintegral_swap (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n)
    {H : Space n × Space n → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H p.swap ∂(uniform K ⊗ₘ chordKernel K hK θ) =
      ∫⁻ p, H p ∂(uniform K ⊗ₘ chordKernel K hK θ) := by
  rw [lintegral_compProd_eq K hK θ (H := fun p => H p.swap) (hH.comp measurable_swap),
    lintegral_compProd_eq K hK θ hH]
  have hΦ : Measurable fun q : ℝ × Space n => W K θ q * H (q.2, q.2 + q.1 • θ) :=
    (measurable_W K hK θ).mul (hH.comp (by fun_prop))
  rw [← (shear_mp θ).lintegral_comp hΦ]
  apply lintegral_congr
  intro q
  simp only [Prod.swap_prod_mk]
  rw [W_shear, neg_smul, add_neg_cancel_right]

lemma map_swap (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    (uniform K ⊗ₘ chordKernel K hK θ).map Prod.swap = uniform K ⊗ₘ chordKernel K hK θ := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, ← lintegral_indicator_one (measurable_swap hs),
    ← lintegral_indicator_one hs]
  exact lintegral_swap K hK θ ((measurable_const.indicator hs))

lemma map_fst (K : Set (Space n)) (hK : MeasurableSet K) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) {θ : Space n} (hθ : ‖θ‖ = 1) :
    (uniform K ⊗ₘ chordKernel K hK θ).map Prod.fst = uniform K := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, ← Set.prod_univ,
    Measure.compProd_apply_prod hs MeasurableSet.univ]
  rw [setLIntegral_congr_fun_ae hs (g := fun _ => 1)]
  · simp
  · filter_upwards [ae_uniform_mem K hK] with x hx _
    exact lineUniform_univ_eq hK hopen hbdd hx hθ

lemma map_snd (K : Set (Space n)) (hK : MeasurableSet K) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) {θ : Space n} (hθ : ‖θ‖ = 1) :
    (uniform K ⊗ₘ chordKernel K hK θ).map Prod.snd = uniform K := by
  conv_lhs => rw [← map_swap K hK θ]
  rw [Measure.map_map measurable_snd measurable_swap]
  exact map_fst K hK hopen hbdd hθ


lemma isBounded_line {K : Set (Space n)} (hbdd : Bornology.IsBounded K)
    (x : Space n) {θ : Space n} (hθ : ‖θ‖ = 1) :
    Bornology.IsBounded {t : ℝ | x + t • θ ∈ K} := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0:ℝ)) (r := R + ‖x‖)).subset ?_
  intro t ht
  have h1 := hR ht
  simp only [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  have : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
    have := norm_sub_le (x + t • θ) x
    simpa using this
  rw [norm_smul, hθ, mul_one] at this
  simpa [Real.norm_eq_abs] using (by linarith : ‖t‖ ≤ R + ‖x‖)

lemma chord_integral_zero {K : Set (Space n)} (hbdd : Bornology.IsBounded K)
    (x : Space n) {θ : Space n} (hθ : ‖θ‖ = 1) {φ : Space n → ℝ}
    (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ∫ y, fderiv ℝ φ y θ ∂lineUniform K x θ = 0 := by
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  have hdiff : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hgc : Continuous fun y => fderiv ℝ φ y θ :=
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero : ∀ y, y ∉ K → φ y = 0 ∧ fderiv ℝ φ y θ = 0 := by
    intro y hy
    have hy' : y ∉ tsupport φ := fun h => hy (hφK h)
    refine ⟨image_eq_zero_of_notMem_tsupport hy', ?_⟩
    have : y ∉ Function.support (fderiv ℝ φ) := fun h => hy' (support_fderiv_subset ℝ h)
    rw [Function.notMem_support] at this
    simp [this]
  rw [integral_lineUniform K x θ hgc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := {t : ℝ | x + t • θ ∈ K})
    (f := fun t => fderiv ℝ φ (x + t • θ) θ) (fun t ht => (hzero _ ht).2)]
  have hcomp : IsCompact (closure {t : ℝ | x + t • θ ∈ K}) :=
    (isBounded_line hbdd x hθ).isCompact_closure
  have hout : ∀ t ∉ closure {t : ℝ | x + t • θ ∈ K}, x + t • θ ∉ K :=
    fun t ht h => ht (subset_closure h)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x + t • θ)) (fderiv ℝ φ (x + t • θ) θ) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • θ) θ t := by
      simpa using ((hasDerivAt_id t).smul_const θ).const_add x
    exact (hdiff (x + t • θ)).hasFDerivAt.comp_hasDerivAt t h1
  rw [integral_eq_zero_of_hasDerivAt_of_integrable hderiv, mul_zero]
  · exact (hgc.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcomp fun t ht => (hzero _ (hout t ht)).2)
  · exact (hφs.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcomp fun t ht => (hzero _ (hout t ht)).1)

lemma enorm_rpow_two (r : ℝ) : ‖r‖ₑ ^ (2:ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

lemma sq_rpow_half (a b : ℝ≥0∞) : (a ^ (1/2:ℝ) * b ^ (1/2:ℝ)) ^ 2 = a * b := by
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

end KVAux_chord_lemma

open HitRunGaps.Spectral HitRunGaps.Spectral.KV

set_option maxHeartbeats 1000000 in
theorem solution {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {θ : Space n} (hθ : ‖θ‖ = 1) (f : Space n → ℝ) (hfm : Measurable f)
    (hf : MemLp f 2 (uniform K)) (φ : Space n → ℝ)
    (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ENNReal.ofReal ((∫ x, f x * fderiv ℝ φ x θ ∂uniform K) ^ 2) ≤
      2 * chordForm K θ f * ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K) := by
  have hK : MeasurableSet K := hopen.measurableSet
  have : IsProbabilityMeasure (uniform K) := KVAux_chord_lemma.isProb_uniform hopen hbdd hne
  set g : Space n → ℝ := fun x => fderiv ℝ φ x θ with hg_def
  have hgc : Continuous g := (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgm : Measurable g := hgc.measurable
  obtain ⟨C, hC⟩ := (hφ.2.1.fderiv_apply (𝕜 := ℝ) θ).exists_bound_of_continuous hgc
  set κ := KVAux_chord_lemma.chordKernel K hK θ
  set ν := uniform K ⊗ₘ κ with hν
  have hfst : ν.map Prod.fst = uniform K := KVAux_chord_lemma.map_fst K hK hopen hbdd hθ
  have hswap : ν.map Prod.swap = ν := KVAux_chord_lemma.map_swap K hK θ
  have hf1 : Integrable f (uniform K) := hf.integrable one_le_two
  have hfg : Integrable (fun x => f x * g x) (uniform K) := by
    have := hf1.bdd_mul hgm.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    simpa [mul_comm] using this
  have i11 : Integrable (fun p : Space n × Space n => f p.1 * g p.1) ν := by
    have : Integrable (fun x => f x * g x) (ν.map Prod.fst) := by rw [hfst]; exact hfg
    exact this.comp_measurable measurable_fst
  have if1 : Integrable (fun p : Space n × Space n => f p.1) ν := by
    have : Integrable f (ν.map Prod.fst) := by rw [hfst]; exact hf1
    exact this.comp_measurable measurable_fst
  have i12 : Integrable (fun p : Space n × Space n => f p.1 * g p.2) ν := by
    have := if1.bdd_mul (hgm.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.2)
    simpa [mul_comm] using this
  have i21 : Integrable (fun p : Space n × Space n => f p.2 * g p.1) ν := by
    have : Integrable (fun p : Space n × Space n => f p.1 * g p.2) (ν.map Prod.swap) := by
      rw [hswap]; exact i12
    exact this.comp_measurable measurable_swap
  have hZ : ∫ p, f p.2 * g p.1 ∂ν = 0 := by
    have h1 : ∫ p, f p.2 * g p.1 ∂ν = ∫ p, f p.1 * g p.2 ∂(ν.map Prod.swap) := by
      rw [integral_map (f := fun p : Space n × Space n => f p.1 * g p.2)
        measurable_swap.aemeasurable
        (by fun_prop : Measurable fun p : Space n × Space n => f p.1 * g p.2).aestronglyMeasurable]
      rfl
    rw [h1, hswap, hν, Measure.integral_compProd i12]
    have : ∀ᵐ x ∂uniform K, ∫ y, f x * g y ∂κ x = 0 := by
      filter_upwards with x
      rw [integral_const_mul]
      simp only [κ, KVAux_chord_lemma.chordKernel_apply]
      rw [KVAux_chord_lemma.chord_integral_zero hbdd x hθ hφ, mul_zero]
    rw [integral_congr_ae this, integral_zero]
  have hI : ∫ x, f x * g x ∂uniform K = ∫ p, (f p.1 - f p.2) * g p.1 ∂ν := by
    have h1 : ∫ p, f p.1 * g p.1 ∂ν = ∫ x, f x * g x ∂(ν.map Prod.fst) := by
      rw [integral_map (f := fun x : Space n => f x * g x) measurable_fst.aemeasurable
        (by fun_prop : Measurable fun x : Space n => f x * g x).aestronglyMeasurable]
    rw [hfst] at h1
    rw [← h1]
    have : (fun p : Space n × Space n => (f p.1 - f p.2) * g p.1) =
        fun p => f p.1 * g p.1 - f p.2 * g p.1 := by funext p; ring
    rw [this, integral_sub i11 i21, hZ, sub_zero]
  -- ENNReal estimate
  have hA : ∫⁻ p, ‖f p.1 - f p.2‖ₑ ^ (2:ℝ) ∂ν = 2 * chordForm K θ f := by
    simp_rw [KVAux_chord_lemma.enorm_rpow_two]
    rw [hν, Measure.lintegral_compProd (by fun_prop)]
    rw [chordForm, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rfl
  have hB : ∫⁻ p, ‖g p.1‖ₑ ^ (2:ℝ) ∂ν = ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K) := by
    simp_rw [KVAux_chord_lemma.enorm_rpow_two]
    have h1 : ∫⁻ p, ENNReal.ofReal (g p.1 ^ 2) ∂ν =
        ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(ν.map Prod.fst) := by
      rw [lintegral_map (by fun_prop) measurable_fst]
    rw [h1, hfst, ofReal_integral_eq_lintegral_ofReal]
    · exact Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun x => by
          simp only [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
    · exact Filter.Eventually.of_forall fun x => sq_nonneg _
  have hCS : ‖∫ p, (f p.1 - f p.2) * g p.1 ∂ν‖ₑ ≤
      (∫⁻ p, ‖f p.1 - f p.2‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ) *
        (∫⁻ p, ‖g p.1‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (f := fun p : Space n × Space n => ‖f p.1 - f p.2‖ₑ)
      (g := fun p : Space n × Space n => ‖g p.1‖ₑ) (by fun_prop) (by fun_prop)
    simpa [enorm_mul] using this
  calc ENNReal.ofReal ((∫ x, f x * fderiv ℝ φ x θ ∂uniform K) ^ 2)
      = ‖∫ x, f x * g x ∂uniform K‖ₑ ^ 2 := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ ((∫⁻ p, ‖f p.1 - f p.2‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ) *
        (∫⁻ p, ‖g p.1‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ)) ^ 2 := by
        rw [hI]; gcongr
    _ = 2 * chordForm K θ f * ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K) := by
        rw [KVAux_chord_lemma.sq_rpow_half, hA, hB]
