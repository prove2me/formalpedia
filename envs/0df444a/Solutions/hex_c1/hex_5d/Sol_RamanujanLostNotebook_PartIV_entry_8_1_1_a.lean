-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_8_1_1_a
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:02:13.220896+00:00
-- url     : https://prove2.me/submissions/c1e50391-c141-4107-9bfc-6bd31f4e71a8

import Mathlib

open Filter Topology MeasureTheory Real Chebyshev
open ArithmeticFunction hiding log
open scoped FourierTransform Convolution ComplexConjugate Asymptotics

noncomputable section

/- The prime number theorem. On the logarithmic scale, the bounded error g
has a Laplace transform continuous up to the imaginary axis. -/
private def q (t : ℝ) := ψ (exp t) / exp t
private def g (t : ℝ) := if 0 < t then q t - 1 else 0
private def B := log 4 + 4

private lemma Bpos : 1 ≤ B := by
  unfold B
  linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

private lemma q_bounds (t : ℝ) : 0 ≤ q t ∧ q t ≤ B :=
  ⟨div_nonneg (psi_nonneg _) (exp_pos _).le,
    (div_le_iff₀ (exp_pos _)).mpr (psi_le_const_mul_self (exp_pos _).le)⟩

private lemma g_bound (t : ℝ) : |g t| ≤ B := by
  have := q_bounds t
  unfold g
  split <;> rw [abs_le] <;> constructor <;> linarith [Bpos]

private lemma g_meas : Measurable g :=
  Measurable.ite measurableSet_Ioi
    (((psi_mono.measurable.comp measurable_exp).div measurable_exp).sub_const _) measurable_const

private def damp (a t : ℝ) : ℂ := ↑(g t * exp (-a * t))

private lemma damp_bound {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : ‖damp a t‖ ≤ B := by
  simp only [damp, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  by_cases h : 0 < t
  · exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) h.le))).trans (g_bound t)
  · simp [g, h, (zero_le_one.trans Bpos)]

private lemma damp_int {a : ℝ} (ha : 0 < a) : Integrable (damp a) := by
  have h : Integrable (Set.indicator (Set.Ioi 0) (fun t : ℝ ↦ B * exp (-a * t))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul B)
  refine h.mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun t ↦ ?_)
  · unfold damp
    have := g_meas
    fun_prop
  · by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), damp, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (g_bound _) (exp_pos _).le
    · simp [Set.indicator, damp, g, ht]

private lemma psi_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (vonMangoldt n : ℂ)) s =
      s * ∫ t in Set.Ioi (0 : ℝ), (q t : ℂ) * Complex.exp ((1 - s) * t) := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, vonMangoldt k) =O[atTop]
      (fun n ↦ (n : ℝ) ^ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun n ↦ ?_)
    have he : Finset.Icc 1 n = Finset.Ioc 0 n := by ext; simp [Nat.one_le_iff_ne_zero]
    rw [he, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    simpa [psi, B, Real.norm_of_nonneg (Finset.sum_nonneg
      (fun _ _ ↦ vonMangoldt_nonneg))] using psi_le_const_mul_self (x := n) (by positivity)
  rw [LSeries_eq_mul_integral_of_nonneg _ zero_le_one hs hO (fun _ ↦ vonMangoldt_nonneg)]
  congr 1
  rw [← exp_zero]
  rw [← integral_comp_exp_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have he : Finset.Icc 1 ⌊exp t⌋₊ = Finset.Ioc 0 ⌊exp t⌋₊ := by ext; simp [Nat.one_le_iff_ne_zero]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos t).ne'),
    ← Complex.ofReal_log (exp_pos t).le, log_exp]
  simp only [he, q, psi, Complex.ofReal_div, Complex.ofReal_sum, Complex.real_smul, Complex.ofReal_exp]
  rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
  calc
    _ = (∑ k ∈ Finset.Ioc 0 ⌊exp t⌋₊, (vonMangoldt k : ℂ)) *
        (Complex.exp t * Complex.exp (↑t * -(s + 1)) * Complex.exp t) := by ring
    _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf

private def auxZ (s : ℂ) := vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) s

private lemma auxZ_eq {s : ℂ} (hs : 1 < s.re) :
    auxZ s = LSeries (fun n ↦ (vonMangoldt n : ℂ)) s - 1 / (s - 1) := by
  have he : vonMangoldt.residueClass (1 : ZMod 1) = fun n ↦ vonMangoldt n := by
    ext n
    simp [vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 1]
  simpa [auxZ, he] using vonMangoldt.eqOn_LFunctionResidueClassAux
    (isUnit_one (M := ZMod 1)) (show s ∈ {s : ℂ | 1 < s.re} from hs)

private def lineZ (a y : ℝ) : ℂ := 1 + |a| + ↑(2 * π * y) * Complex.I
private def boundary (a y : ℝ) : ℂ := (auxZ (lineZ a y) - 1) / lineZ a y

private lemma lineZ_re (a y : ℝ) : (lineZ a y).re = 1 + |a| := by simp [lineZ]

private lemma boundary_cont : Continuous (Function.uncurry boundary) := by
  have hl : Continuous (Function.uncurry lineZ) := by unfold Function.uncurry lineZ; fun_prop
  have hc : Continuous (auxZ ∘ Function.uncurry lineZ) :=
    (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp_continuous hl
      (fun p ↦ show 1 ≤ (lineZ p.1 p.2).re by rw [lineZ_re]; simp)
  refine (hc.sub continuous_const).div hl fun p h ↦ ?_
  have := lineZ_re p.1 p.2
  change lineZ p.1 p.2 = 0 at h
  rw [h, Complex.zero_re] at this
  linarith [abs_nonneg p.1]

private lemma damp_transform {a : ℝ} (ha : 0 < a) (y : ℝ) :
    𝓕 (damp a) y = boundary a y := by
  let s := lineZ a y
  have hs : 1 < s.re := by simp [s, lineZ_re, abs_of_pos ha, ha]
  have hs0 : s ≠ 0 := by rintro h; norm_num [h] at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro h; simp [h] at hs)
  have hneg : (1 - s).re < 0 := by simp; linarith
  let E (t : ℝ) := Complex.exp ((1 - s) * t)
  have hE : IntegrableOn E (Set.Ioi 0) := integrableOn_exp_mul_complex_Ioi hneg _
  have hq : IntegrableOn (fun t ↦ (q t : ℂ) * E t) (Set.Ioi 0) := by
    refine (hE.norm.const_mul B).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · have hm : Measurable q := (psi_mono.measurable.comp measurable_exp).div measurable_exp
      unfold E
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (q_bounds t).1]
      exact mul_le_mul_of_nonneg_right (q_bounds t).2 (norm_nonneg _)
  rw [Real.fourier_real_eq_integral_exp_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioi 0) (by intro t ht; change ¬ 0 < t at ht; simp [damp, g, ht])]
  trans ∫ t in Set.Ioi (0 : ℝ), ((q t : ℂ) * E t - E t)
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [smul_eq_mul, damp, g, if_pos (Set.mem_Ioi.mp ht), Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, E]
    rw [← sub_one_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [s, lineZ, abs_of_pos ha]
    push_cast
    ring
  rw [integral_sub hq hE]
  change _ - (∫ t : ℝ in Set.Ioi 0, Complex.exp ((1 - s) * t)) = (auxZ s - 1) / s
  rw [integral_exp_mul_complex_Ioi hneg, auxZ_eq hs, psi_LSeries hs]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, E]
  rw [show 1 - s = -(s - 1) by ring, neg_div_neg_eq]
  field_simp
  ring

/- A positive kernel with compactly supported Fourier transform, obtained
by squaring the Fourier transform of a smooth even bump. -/
private lemma kernel_exists :
    ∃ (φ : ℝ → ℂ) (K : ℝ → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
      (∀ t, 𝓕 φ t = (K t : ℂ)) ∧ Continuous K ∧ (∀ t, 0 ≤ K t) ∧ 0 < ∫ t, K t := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f (t : ℝ) : ℂ := b t
  have hf : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hi : Integrable f := hd.continuous.integrable_of_hasCompactSupport hf
  let F := hf.toSchwartzMap hd
  refine ⟨f ⋆[ContinuousLinearMap.mul ℂ ℂ] f, fun t ↦ ‖𝓕 F t‖ ^ 2,
    hf.continuous_convolution_right _ hi.locallyIntegrable hd.continuous,
    hf.convolution _ hf, ?_, (𝓕 F).continuous.norm.pow 2, fun t ↦ sq_nonneg _, ?_⟩
  · intro t
    have hreal : conj (𝓕 f t) = 𝓕 f t := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
      conv_lhs => rw [← integral_neg_eq_self]
      congr 1
      ext1 x
      have htwo : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
      simp [f, b.neg, ← Complex.exp_conj, htwo]
    rw [Real.fourier_mul_convolution_eq hi hi]
    simpa only [hreal, Complex.normSq_eq_norm_sq] using! Complex.mul_conj (𝓕 f t)
  · rw [SchwartzMap.integral_norm_sq_fourier]
    refine (F.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hf.comp_left (g := fun z ↦ ‖z‖ ^ 2) (by simp)) (fun _ ↦ sq_nonneg _) (x := 0) ?_
    change ‖f 0‖ ^ 2 ≠ 0
    simp [f, show b 0 = 1 from b.eventuallyEq_one.eq_of_nhds]

private lemma fourier_pair {f h : ℝ → ℂ} (hf : Integrable f) (hh : Integrable h) (u : ℝ) :
    (∫ t, 𝓕 f t * h (t + u)) = 𝓕 (fun y ↦ f y * 𝓕 h y) (-u) := by
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := LinearMap.mul ℝ ℝ) continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ ↦ p.1 * p.2) by fun_prop) hf (hh.comp_add_right u)
  have hf' (v : ℝ → ℂ) : Fourier.fourierIntegral 𝐞 volume v = 𝓕 v :=
    funext fun y ↦ (Real.fourier_real_eq v y).symm
  have hflip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ := by ext; exact mul_comm _ _
  rw [hflip] at he
  change (∫ t, Fourier.fourierIntegral 𝐞 volume f t * h (t + u)) =
    ∫ y, f y * Fourier.fourierIntegral 𝐞 volume (h ∘ fun t ↦ t + u) y at he
  rw [hf', Fourier.fourierIntegral_comp_add_right, hf'] at he
  rw [he, Real.fourier_real_eq]
  simp only [mul_neg, neg_neg, mul_comm u, Circle.smul_def, smul_eq_mul, mul_left_comm]

private lemma fourier_scale (f : ℝ → ℂ) (r y : ℝ) (hr : 0 < r) :
    𝓕 (fun t ↦ f (t / r)) y = (r : ℂ) * 𝓕 f (r * y) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← Complex.real_smul,
    ← abs_of_pos hr, ← Measure.integral_comp_div]
  congr 1
  ext1 t
  rw [abs_of_pos hr, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

set_option maxHeartbeats 600000 in
private lemma smooth_limit {φ : ℝ → ℂ} {K : ℝ → ℝ} (hc : Continuous φ)
    (hp : HasCompactSupport φ) (he : ∀ t, 𝓕 φ t = (K t : ℂ))
    (hK : Continuous K) (hI : Integrable K) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ ↦ ∫ t, K t * g (t / r + u)) atTop (𝓝 0) := by
  let H (a y : ℝ) := φ y * ((r : ℂ) * boundary a (r * y))
  have hcH : Continuous (Function.uncurry H) := by
    have hcB := boundary_cont.comp (show Continuous (fun p : ℝ × ℝ ↦ (p.1, r * p.2)) by fun_prop)
    simp only [Function.comp_def, Function.uncurry] at hcB
    change Continuous (fun p : ℝ × ℝ ↦ φ p.2 * ((r : ℂ) * boundary p.1 (r * p.2)))
    exact (hc.comp continuous_snd).mul (continuous_const.mul hcB)
  have hparam (v : ℝ) : Continuous (fun a ↦ 𝓕 (H a) v) := by
    simp_rw [Real.fourier_real_eq]
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun a y ↦ 𝐞 (-(y * v)) • H a y)
      (by
        change Continuous (fun p : ℝ × ℝ ↦ 𝐞 (-(p.2 * v)) • Function.uncurry H p)
        exact (continuous_fourierChar.comp (continuous_snd.mul continuous_const).neg).smul hcH)
      hp.isCompact
    refine hi.congr fun a ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp [H, image_eq_zero_of_notMem_tsupport hy]
  have hid (u : ℝ) :
      (↑(∫ t, K t * g (t / r + u)) : ℂ) = 𝓕 (H 0) (-(r * u)) := by
    rw [← integral_complex_ofReal]
    have ht : Tendsto (fun a ↦ ∫ t, 𝓕 φ t * damp a ((t + r * u) / r)) (𝓝[>] 0)
        (𝓝 (∫ t, (↑(K t * g (t / r + u)) : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖K t‖ * B)
        (Eventually.of_forall fun a ↦ ?_) ?_ (hI.norm.mul_const B) (ae_of_all _ fun t ↦ ?_)
      · simp_rw [he]
        unfold damp
        have := g_meas
        exact Measurable.aestronglyMeasurable (by fun_prop)
      · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        filter_upwards with t
        rw [norm_mul, he, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (damp_bound ha.le _) (norm_nonneg _)
      · rw [he, add_div, mul_div_cancel_left₀ _ hr.ne']
        have h : Continuous (fun a ↦ (K t : ℂ) * damp a (t / r + u)) := by unfold damp; fun_prop
        simpa [damp] using ((h.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    refine tendsto_nhds_unique ht (((hparam (-(r * u))).tendsto 0).mono_left
      nhdsWithin_le_nhds |>.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hi : Integrable (fun t ↦ damp a (t / r)) := by
      simp_rw [div_eq_inv_mul]
      exact (integrable_comp_mul_left_iff _ (inv_ne_zero hr.ne')).mpr (damp_int ha)
    rw [fourier_pair (hc.integrable_of_hasCompactSupport hp) hi]
    simp_rw [fun y ↦ fourier_scale (damp a) r y hr, damp_transform ha]
    rfl
  have hrl := (Real.zero_at_infty_fourier (H 0)).comp
    ((tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact).comp
      (tendsto_id.const_mul_atTop hr))
  have hr' : Tendsto (fun u ↦ 𝓕 (H 0) (-(r * u))) atTop (𝓝 0) := hrl
  simp_rw [← hid] at hr'
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hr'

/- Every sufficiently late interval contains a point where the error
is small from the prescribed side. -/
private lemma nearby {δ ε c : ℝ} (hd : 0 < δ) (he : 0 < ε) (hc : |c| = 1) :
    ∀ᶠ u : ℝ in atTop, ∃ v, |v - u| < δ ∧ c * g v < ε := by
  obtain ⟨φ, K, hφ, hp, hF, hK, hn, hpos⟩ := kernel_exists
  have hi := Integrable.of_integral_ne_zero hpos.ne'
  let W (r t : ℝ) := K t * (if |t / r| < δ then ε else -B)
  have hb : 0 ≤ B := zero_le_one.trans Bpos
  have hw : Tendsto (fun r ↦ ∫ t, W r t) atTop (𝓝 (∫ t, K t * ε)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖K t‖ * (ε + B))
      (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ae_of_all _ fun t ↦ ?_)
      (hi.norm.mul_const _) (ae_of_all _ fun t ↦ ?_)
    · unfold W
      apply Measurable.aestronglyMeasurable
      exact hK.measurable.mul (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        measurable_const measurable_const)
    · unfold W
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      split <;> simp [Real.norm_eq_abs, abs_of_pos he, abs_of_nonneg hb, hb, he.le]
    · have ht : Tendsto (fun r : ℝ ↦ |t / r|) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := t) |>.div_atTop tendsto_id).abs
      exact tendsto_const_nhds.congr' ((ht.eventually (gt_mem_nhds hd)).mono
        fun r hr ↦ by simp [W, hr])
  rw [integral_mul_const] at hw
  obtain ⟨r, hr, hw'⟩ := ((eventually_gt_atTop 0).and
    (hw.eventually (lt_mem_nhds (mul_pos hpos he)))).exists
  have ht := (smooth_limit hφ hp hF hK hi hr).mul_const c
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hw')] with u hu
  by_contra! h
  rw [← integral_mul_const] at hu
  apply hu.not_ge
  refine integral_mono (Integrable.of_integral_ne_zero hw'.ne') ?_ ?_
  · refine ((hi.norm.mul_const B).mono' ?_ ?_).mul_const c
    · have := g_meas
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (g_bound _) (norm_nonneg _)
  · intro t
    dsimp only [W]
    rw [mul_assoc, mul_comm (g _) c]
    apply mul_le_mul_of_nonneg_left _ (hn t)
    split
    · rename_i ht
      exact h _ (by simpa using ht)
    · exact (abs_le.mp (show |c * g (t / r + u)| ≤ B by
        rw [abs_mul, hc, one_mul]; exact g_bound _)).1

private lemma q_slow {t v d : ℝ} (ht : t ≤ v) (hv : v - t ≤ d) :
    q t - q v ≤ (exp d - 1) * B := by
  have h : q t ≤ exp d * q v := calc
    _ ≤ exp (v - t) * q v := by
      unfold q
      rw [exp_sub, div_mul_div_comm, mul_comm (exp t), mul_div_mul_left _ _ (exp_pos v).ne']
      exact div_le_div_of_nonneg_right (psi_mono (exp_le_exp.mpr ht)) (exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hv) (q_bounds _).1
  have := mul_le_mul_of_nonneg_left (q_bounds v).2
    (sub_nonneg.mpr (one_le_exp_iff.mpr ((sub_nonneg.mpr ht).trans hv)))
  linarith

private lemma psi_limit : Tendsto (fun x : ℝ ↦ ψ x / x) atTop (𝓝 1) := by
  suffices h : Tendsto q atTop (𝓝 1) by
    refine (h.comp tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [Function.comp, q, exp_log hx]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := half_pos hε
  have hcont : Continuous (fun d : ℝ ↦ (exp (2*d) - 1) * B) := by fun_prop
  have hsmall' : ∀ᶠ d : ℝ in 𝓝[>] 0, (exp (2*d) - 1) * B < ε / 2 :=
    (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show (exp (2*0) - 1) * B < ε / 2 by simpa using he))
  obtain ⟨d, hd, hsmall⟩ := (Eventually.and
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin) hsmall').exists
  change 0 < d at hd
  filter_upwards [eventually_gt_atTop (2*d),
    (tendsto_atTop_add_const_right _ d tendsto_id).eventually (nearby hd he (abs_one (α := ℝ))),
    (tendsto_atTop_add_const_right _ (-d) tendsto_id).eventually
      (nearby hd he (show |(-1 : ℝ)| = 1 by simp))] with t ht h₁ h₂
  obtain ⟨v, hv, hv'⟩ := h₁
  obtain ⟨w, hw, hw'⟩ := h₂
  simp only [abs_lt, id_eq] at hv hw
  simp only [g, if_pos (show 0 < v by linarith), if_pos (show 0 < w by linarith)] at hv' hw'
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [q_slow (t := w) (v := t) (d := 2*d) (by linarith) (by linarith)]
  · linarith [q_slow (t := t) (v := v) (d := 2*d) (by linarith) (by linarith)]

private lemma theta_limit : Tendsto (fun x : ℝ ↦ θ x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have h := psi_limit.sub ((tendsto_const_nhds (x := C)).div_atTop tendsto_sqrt_atTop)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h psi_limit ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h' : C / √x = C * √x / x := by
      rw [div_eq_div_iff (sqrt_pos.mpr hx).ne' hx.ne', mul_assoc, mul_self_sqrt hx.le]
    rw [h', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [hC x]) hx.le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (theta_le_psi _) hx.le

open Finset

/- Keep the whole truncated exponential: its derivative shifts the
index by one, exactly as removing a prime factor does. -/
private def P (k : ℕ) (x : ℝ) := ∑ j ∈ range (k+1), log (log x) ^ j / (j.factorial : ℝ)

private lemma P_zero (x : ℝ) : P 0 x = 1 := by simp [P]

private lemma P_step (k : ℕ) (x : ℝ) :
    P (k+1) x = P k x + log (log x) ^ (k+1) / ((k+1).factorial : ℝ) :=
  sum_range_succ _ _

private lemma P_le (k : ℕ) {x : ℝ} (hx : 1 ≤ log x) : P k x ≤ P (k+1) x := by
  rw [P_step]
  have := log_nonneg hx
  exact le_add_of_nonneg_right (by positivity)

private lemma P_pos (k : ℕ) {x : ℝ} (hx : 1 ≤ log x) : 0 < P k x := by
  induction k with
  | zero => rw [P_zero]; exact one_pos
  | succ k ih => exact ih.trans_le (P_le k hx)

private lemma P_top (k : ℕ) : Tendsto (P (k+1)) atTop atTop := by
  induction k with
  | zero =>
    change Tendsto (fun x ↦ P (0+1) x) atTop atTop
    simpa [P_step, P_zero] using
      (tendsto_atTop_add_const_left atTop 1 (tendsto_log_atTop.comp tendsto_log_atTop))
  | succ k ih =>
    refine tendsto_atTop_mono' _ ?_ ih
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx
    exact P_le _ hx

private def S (k : ℕ) (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter (fun n ↦ n.primeFactorsList.length ≤ k)
private def A (k : ℕ) (x : ℝ) : ℝ := (S k x).card
private def H (k : ℕ) (x : ℝ) := ∑ n ∈ S k x, (n : ℝ)⁻¹
private def W (k : ℕ) (x : ℝ) := ∑ n ∈ S k x, log n

private lemma mem_S {x : ℝ} (hx : 0 ≤ x) {n k : ℕ} :
    n ∈ S k x ↔ 0 < n ∧ (n : ℝ) ≤ x ∧ n.primeFactorsList.length ≤ k := by
  simp [S, Nat.le_floor_iff hx, and_assoc]

private lemma S_zero {x : ℝ} (hx : 1 ≤ x) : S 0 x = {1} := by
  ext n
  rw [mem_S (zero_le_one.trans hx)]
  simp only [Nat.le_zero, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil, mem_singleton]
  constructor
  · rintro ⟨hn, _, h⟩; omega
  · rintro rfl; simpa

private lemma A_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : A k x ≤ x := by
  refine le_trans ?_ (Nat.floor_le hx)
  unfold A S
  exact_mod_cast (card_filter_le _ _).trans (by simp)

private lemma A_small (k : ℕ) :
    Tendsto (fun x : ℝ ↦ A k x / (x * P k x)) atTop (𝓝 0) := by
  cases k with
  | zero =>
    refine tendsto_id.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp [A, S_zero hx, P_zero]
  | succ k =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (P_top k).inv_tendsto_atTop ?_ ?_
    · filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually
        (eventually_ge_atTop 1)] with x hx hl
      exact div_nonneg (Nat.cast_nonneg _) (mul_pos hx (P_pos _ hl)).le
    · filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually
        (eventually_ge_atTop 1)] with x hx hl
      rw [Pi.inv_apply, div_le_iff₀ (mul_pos hx (P_pos _ hl)), mul_left_comm,
        inv_mul_cancel₀ (P_pos _ hl).ne', mul_one]
      exact A_le _ hx.le

private lemma reindex {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ Ioc 0 ⌊x / m⌋₊, f m d := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun z _ ↦ ⟨z.2.1, z.2.2⟩) (fun z _ ↦ ⟨z.1 * z.2, z.1, z.2⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨n,m,d⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hn, hn'⟩, rfl, hne⟩ := h
    have hm := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    have hd := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    refine ⟨⟨hm, (Nat.le_mul_of_pos_right _ hd).trans hn'⟩, hd, ?_⟩
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast (Nat.le_floor_iff hx).mp hn'
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hm, _⟩, hd, hmd⟩ := h
    refine ⟨⟨Nat.mul_pos hm hd, ?_⟩, trivial, (Nat.mul_pos hm hd).ne'⟩
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity), mul_comm] at hmd
    rw [Nat.le_floor_iff hx, Nat.cast_mul]
    exact hmd
  · rintro ⟨n,m,d⟩ h
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h
    simp [h.2.1]

private lemma W_expand (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    W (k+1) x = ∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ Ioc 0 ⌊x / m⌋₊,
      if (m*d).primeFactorsList.length ≤ k+1 then vonMangoldt d else 0 := by
  rw [← reindex hx (fun m d ↦ if (m*d).primeFactorsList.length ≤ k+1 then vonMangoldt d else 0)]
  unfold W S
  rw [sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  trans ∑ p ∈ n.divisorsAntidiagonal,
    if n.primeFactorsList.length ≤ k+1 then vonMangoldt p.2 else 0
  · rw [Nat.sum_divisorsAntidiagonal' (fun _ d ↦
      if n.primeFactorsList.length ≤ k+1 then vonMangoldt d else 0)]
    split <;> simp [*, vonMangoldt_sum]
  · exact sum_congr rfl fun p hp ↦ by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

private lemma W_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ m ∈ S k x, θ (x / m)) ≤ W (k+1) x ∧
    W (k+1) x ≤ ∑ m ∈ S k x, ψ (x / m) := by
  rw [W_expand k hx, S, sum_filter, sum_filter]
  have hlen {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
      (m*d).primeFactorsList.length = m.primeFactorsList.length + d.primeFactorsList.length :=
    (Nat.perm_primeFactorsList_mul hm.ne' hd.ne').length_eq.trans List.length_append
  constructor
  · refine sum_le_sum fun m hm ↦ ?_
    split
    · rename_i hmk
      rw [theta, sum_filter]
      refine sum_le_sum fun d hd ↦ ?_
      by_cases hp : d.Prime
      · rw [if_pos hp, hlen (mem_Ioc.mp hm).1 (mem_Ioc.mp hd).1, Nat.primeFactorsList_prime hp,
          List.length_singleton, if_pos (Nat.add_le_add_right hmk 1), vonMangoldt_apply_prime hp]
      · rw [if_neg hp]; split <;> simp
    · exact sum_nonneg fun _ _ ↦ by split <;> simp
  · refine sum_le_sum fun m hm ↦ ?_
    split
    · exact sum_le_sum fun _ _ ↦ by split <;> simp
    · rename_i hmk
      apply le_of_eq
      refine sum_eq_zero fun d hd ↦ ?_
      rw [hlen (mem_Ioc.mp hm).1 (mem_Ioc.mp hd).1]
      split
      · have hz : d.primeFactorsList.length = 0 := by omega
        have he := (Nat.primeFactorsList_eq_nil d).mp (List.length_eq_zero_iff.mp hz)
        rw [he.resolve_left (mem_Ioc.mp hd).1.ne', vonMangoldt_apply_one]
      · rfl

private lemma tendsto_window {f : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ l u : ℝ → ℝ,
      Tendsto l atTop (𝓝 (1 - ε)) ∧ Tendsto u atTop (𝓝 (1 + ε)) ∧
      ∀ᶠ x in atTop, l x ≤ f x ∧ f x ≤ u x) : Tendsto f atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨l, u, hl, hu, hb⟩ := h _ (half_pos hε)
  filter_upwards [hb, hl.eventually (lt_mem_nhds (show 1 - ε < 1 - ε/2 by linarith)),
    hu.eventually (gt_mem_nhds (show 1 + ε/2 < 1 + ε by linarith))] with x hx h₁ h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma prime_bounds {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ y : ℝ, 0 ≤ y →
      (1-ε)*y - C ≤ θ y ∧ ψ y ≤ (1+ε)*y + C := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((theta_limit.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))).and
    (psi_limit.eventually (gt_mem_nhds (show 1 < 1+ε by linarith)))))
  have ha' := (ha a le_rfl).1
  have hb : a ≤ B*a := le_mul_of_one_le_left ha'.le Bpos
  refine ⟨B*a, fun y hy ↦ ?_⟩
  rcases le_total a y with h | h
  · obtain ⟨hp, hl, hu⟩ := ha y h
    rw [lt_div_iff₀ hp] at hl
    rw [div_lt_iff₀ hp] at hu
    constructor <;> linarith
  · have := (psi_le_const_mul_self hy).trans
      (mul_le_mul_of_nonneg_left h (zero_le_one.trans Bpos))
    change ψ y ≤ B*a at this
    constructor <;> nlinarith [theta_nonneg y]

private lemma sum_affine (k : ℕ) (x a c : ℝ) :
    (∑ m ∈ S k x, (a * (x / m) + c)) = a * (x * H k x) + A k x * c := by
  simp only [sum_add_distrib, H, A, mul_sum, sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma weighted_step {k : ℕ}
    (h : Tendsto (fun x ↦ H k x / P k x) atTop (𝓝 1)) :
    Tendsto (fun x ↦ W (k+1) x / (x * P k x)) atTop (𝓝 1) := by
  apply tendsto_window
  intro ε he
  obtain ⟨C, hC⟩ := prime_bounds he
  let R (a c x : ℝ) := a * (H k x / P k x) + A k x / (x * P k x) * c
  have hR (a c : ℝ) : Tendsto (R a c) atTop (𝓝 a) := by
    simpa [R] using (h.const_mul a).add ((A_small k).mul_const c)
  refine ⟨_, _, hR (1-ε) (-C), hR (1+ε) C, ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x hx hl
  have heq (a c : ℝ) : R a c x =
      (∑ m ∈ S k x, (a * (x / m) + c)) / (x * P k x) := by
    rw [sum_affine]
    unfold R
    have := P_pos k hl
    field_simp
  rw [heq, heq, div_le_div_iff_of_pos_right (mul_pos hx (P_pos _ hl)),
    div_le_div_iff_of_pos_right (mul_pos hx (P_pos _ hl))]
  obtain ⟨hlo, hhi⟩ := W_bounds k hx.le
  constructor
  · refine le_trans (sum_le_sum fun m _ ↦ ?_) hlo
    exact (hC (x/m) (by positivity)).1
  · exact hhi.trans (sum_le_sum fun m _ ↦ (hC (x/m) (by positivity)).2)

private def weight (x : ℝ) := (x * log x)⁻¹

private lemma weight_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt weight (-(log x + 1) / (x * log x)^2) x := by
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  simpa only [one_mul, mul_inv_cancel₀ hx'.ne'] using!
    (((hasDerivAt_id' x).fun_mul (hasDerivAt_log hx'.ne')).fun_inv
      (mul_pos hx' hl).ne')

private lemma P_deriv (k : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (P (k+1)) (weight x * P k x) x := by
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  have hd : HasDerivAt (fun y ↦ log (log y)) (weight x) x := by
    simpa [weight, div_eq_mul_inv, mul_comm] using (hasDerivAt_log hx'.ne').log hl.ne'
  have ht (j : ℕ) : HasDerivAt
      (fun y ↦ log (log y) ^ (j+1) / ((j+1).factorial : ℝ))
      (weight x * (log (log x) ^ j / (j.factorial : ℝ))) x := by
    apply ((hd.fun_pow (j+1)).div_const ((j+1).factorial : ℝ)).congr_deriv
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) < j.factorial := by positivity
    field_simp
  induction k with
  | zero =>
    have hz : HasDerivAt (P 0) 0 x := by
      simpa only [show P 0 = fun _ ↦ 1 from funext P_zero] using hasDerivAt_const x (1 : ℝ)
    rw [show P (0+1) = _ from funext (P_step 0)]
    simpa [P_zero] using hz.fun_add (ht 0)
  | succ k ih =>
    rw [show P (k+1+1) = _ from funext (P_step (k+1)), P_step k x, mul_add]
    exact ih.fun_add (ht (k+1))

private def coeff (k n : ℕ) := if n.primeFactorsList.length ≤ k then log n else 0
private def adjusted (k : ℕ) (x : ℝ) := H k x - weight x * W k x
private def density (k : ℕ) (t : ℝ) := -(deriv weight t * W k t)

private lemma W_coeff (k : ℕ) (x : ℝ) : W k x = ∑ n ∈ Icc 0 ⌊x⌋₊, coeff k n := by
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp [W, S, sum_filter, coeff]

private lemma adjusted_increment (k : ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntegrableOn (density k) (Set.Ioc a b) ∧
      adjusted k b - adjusted k a = ∫ t in Set.Ioc a b, density k t := by
  have ht (t : ℝ) (h : t ∈ Set.Icc a b) : 1 < t := ha.trans_le h.1
  have ha' := zero_lt_one.trans ha
  have hi : IntegrableOn (deriv weight) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    intro t h
    have hp := zero_lt_one.trans (ht t h)
    have hl := log_pos (ht t h)
    have hc : ContinuousAt (fun x ↦ -(log x + 1) / (x * log x)^2) t := by
      fun_prop (disch := positivity)
    exact hc.continuousWithinAt.congr (fun y hy ↦ (weight_deriv (ht y hy)).deriv)
      (weight_deriv (ht t h)).deriv
  constructor
  · unfold density
    simp_rw [W_coeff]
    exact ((integrableOn_mul_sum_Icc (coeff k) (m := 0) ha'.le hi).mono_set
      Set.Ioc_subset_Icc_self).neg
  have he := sum_mul_eq_sub_sub_integral_mul (coeff k) ha'.le hab
    (fun t h ↦ (weight_deriv (ht t h)).differentiableAt) hi
  have hs : H k b - H k a = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, weight n * coeff k n := by
    unfold H S
    rw [sum_filter, sum_filter, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hab),
      add_sub_cancel_left]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn' := ha.trans ((Nat.floor_lt ha'.le).mp (mem_Ioc.mp hn).1)
    have hl := log_pos hn'
    unfold coeff weight
    split
    · field_simp
    · simp
  rw [he] at hs
  simp only [adjusted, density, W_coeff, integral_neg]
  linarith

private lemma P_increment (k : ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntegrableOn (fun t ↦ weight t * P k t) (Set.Ioc a b) ∧
    (∫ t in Set.Ioc a b, weight t * P k t) = P (k+1) b - P (k+1) a := by
  have hi : IntegrableOn (fun t ↦ weight t * P k t) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have hp := ha.trans_le ht.1
    have hc : ContinuousAt (P k) t := by
      cases k with
      | zero => rw [show P 0 = fun _ ↦ 1 from funext P_zero]; exact continuousAt_const
      | succ j => exact (P_deriv j hp).continuousAt
    exact ((weight_deriv hp).continuousAt.mul hc).continuousWithinAt
  refine ⟨hi.mono_set Set.Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [Set.uIcc_of_le hab]
    exact fun t ht ↦ P_deriv _ (ha.trans_le ht.1)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi

private lemma adjusted_limit {k : ℕ}
    (hw : Tendsto (fun x ↦ W (k+1) x / (x * P k x)) atTop (𝓝 1)) :
    Tendsto (fun x ↦ adjusted (k+1) x / P (k+1) x) atTop (𝓝 1) := by
  let D (t : ℝ) := weight t * P k t
  have hd : Tendsto (fun t ↦ density (k+1) t / D t) atTop (𝓝 1) := by
    have h := hw.mul (tendsto_log_atTop.inv_tendsto_atTop.const_add 1)
    rw [add_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
    have hx' := zero_lt_one.trans hx
    have hlog := log_pos hx
    have := P_pos k hl
    rw [density, (weight_deriv hx).deriv, Pi.inv_apply]
    unfold D weight
    field_simp
  apply tendsto_window
  intro ε he
  have hb : ∀ᶠ t : ℝ in atTop, 1 < t ∧ 1 ≤ log t ∧
      (1-ε)*D t ≤ density (k+1) t ∧ density (k+1) t ≤ (1+ε)*D t := by
    filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1,
      hd.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)),
      hd.eventually (gt_mem_nhds (show 1 < 1+ε by linarith))] with t ht hl hlo hhi
    have hD : 0 < D t :=
      mul_pos (inv_pos.mpr (mul_pos (zero_lt_one.trans ht) (log_pos ht))) (P_pos _ hl)
    exact ⟨ht, hl, ((lt_div_iff₀ hD).mp hlo).le, ((div_lt_iff₀ hD).mp hhi).le⟩
  obtain ⟨a, ha⟩ := eventually_atTop.mp hb
  let R (c x : ℝ) := (adjusted (k+1) a + c * (P (k+1) x - P (k+1) a)) / P (k+1) x
  have hR (c : ℝ) : Tendsto (R c) atTop (𝓝 c) := by
    have h := ((tendsto_const_nhds (x := adjusted (k+1) a - c * P (k+1) a)).div_atTop
      (P_top k)).add_const c
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [(P_top k).eventually_gt_atTop 0] with x hx
    unfold R
    field_simp
    ring
  refine ⟨_, _, hR (1-ε), hR (1+ε), ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  obtain ⟨hi, hi'⟩ := adjusted_increment (k+1) (ha a le_rfl).1 hx
  obtain ⟨hD, hD'⟩ := P_increment k (ha a le_rfl).1 hx
  have hlo := setIntegral_mono_on (hD.const_mul (1-ε)) hi measurableSet_Ioc
    (fun t ht ↦ (ha t ht.1.le).2.2.1)
  have hhi := setIntegral_mono_on hi (hD.const_mul (1+ε)) measurableSet_Ioc
    (fun t ht ↦ (ha t ht.1.le).2.2.2)
  rw [integral_const_mul, hD', ← hi'] at hlo hhi
  have hp := P_pos (k+1) (ha x hx).2.1
  exact ⟨div_le_div_of_nonneg_right (by linarith) hp.le,
    div_le_div_of_nonneg_right (by linarith) hp.le⟩

private lemma harmonic_step {k : ℕ}
    (hw : Tendsto (fun x ↦ W (k+1) x / (x * P k x)) atTop (𝓝 1)) :
    Tendsto (fun x ↦ H (k+1) x / P (k+1) x) atTop (𝓝 1) := by
  have hzero : Tendsto (fun x ↦ weight x * W (k+1) x / P (k+1) x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hw.div_atTop tendsto_log_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
      exact div_nonneg (mul_nonneg (inv_nonneg.mpr
        (mul_nonneg (zero_lt_one.trans hx).le (log_pos hx).le))
        (sum_nonneg fun n _ ↦ log_natCast_nonneg n)) (P_pos _ hl).le
    · filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
      have hw' : 0 ≤ W (k+1) x := sum_nonneg fun n _ ↦ log_natCast_nonneg n
      have hx' := zero_lt_one.trans hx
      have hl' := log_pos hx
      have hp := P_pos k hl
      refine (div_le_div_of_nonneg_left (mul_nonneg
        (inv_nonneg.mpr (mul_pos hx' hl').le) hw') hp (P_le k hl)).trans_eq ?_
      field_simp
  have h := (adjusted_limit hw).add hzero
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun x ↦ by rw [← add_div, adjusted, sub_add_cancel])

private lemma harmonic_limit (k : ℕ) :
    Tendsto (fun x ↦ H k x / P k x) atTop (𝓝 1) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp [H, S_zero hx, P_zero]
  | succ k ih => exact harmonic_step (weighted_step ih)

/- Remove the logarithmic weight. Below x/(log x)^2 the trivial count
already suffices; above it the logarithm is uniformly equivalent to log x. -/
private lemma count_bounds (k : ℕ) {x : ℝ} (hx : 1 < x) (hl : 1 ≤ log x) :
    W k x ≤ A k x * log x ∧
    A k x * (log x - 2 * log (log x)) ≤ W k x + x / log x := by
  have hx' := zero_lt_one.trans hx
  have hl' := log_pos hx
  let y := x / (log x)^2
  have hy : 0 < y := by unfold y; positivity
  have hyx : y ≤ x := div_le_self hx'.le (one_le_pow₀ hl)
  have hsum (z : ℝ) : (∑ _n ∈ S k x, z) = A k x * z := by
    rw [sum_const, nsmul_eq_mul, A]
  constructor
  · rw [← hsum]
    refine sum_le_sum fun n hn ↦ ?_
    obtain ⟨hn, hn', _⟩ := (mem_S hx'.le).mp hn
    exact log_le_log (by positivity) hn'
  have hlog : log y = log x - 2 * log (log x) := by
    rw [show y = x / (log x)^2 from rfl, log_div hx'.ne' (by positivity), log_pow]
    norm_num
  have hfilter : (S k x).filter (fun n : ℕ ↦ (n : ℝ) ≤ y) = S k y := by
    ext n
    rw [mem_filter, mem_S hx'.le, mem_S hy.le]
    exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1.trans hyx, h.2.2⟩, h.2.1⟩⟩
  rw [← hlog, ← hsum]
  calc
    _ ≤ ∑ n ∈ S k x, (log n + if (n : ℝ) ≤ y then log x else 0) := by
      refine sum_le_sum fun n _ ↦ ?_
      split
      · exact (log_le_log hy hyx).trans (le_add_of_nonneg_left (log_natCast_nonneg _))
      · rename_i hn
        rw [add_zero]
        exact log_le_log hy (le_of_not_ge hn)
    _ = W k x + A k y * log x := by
      rw [sum_add_distrib, ← sum_filter, hfilter, sum_const, nsmul_eq_mul]
      rfl
    _ ≤ W k x + y * log x := add_le_add le_rfl (mul_le_mul_of_nonneg_right (A_le _ hy.le) hl'.le)
    _ = _ := by unfold y; field_simp

private lemma count_limit (k : ℕ) :
    Tendsto (fun x ↦ A (k+1) x / (x / log x * P k x)) atTop (𝓝 1) := by
  have hw := weighted_step (harmonic_limit k)
  have hlog : Tendsto (fun x ↦ log (log x) / log x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hd : Tendsto (fun x ↦ 1 - 2 * (log (log x) / log x)) atTop (𝓝 1) := by
    simpa using (hlog.const_mul 2).const_sub 1
  have he : Tendsto (fun x ↦ (log x)⁻¹ / P k x) atTop (𝓝 0) := by
    cases k with
    | zero => simpa [P_zero] using! tendsto_log_atTop.inv_tendsto_atTop
    | succ k => exact tendsto_log_atTop.inv_tendsto_atTop.div_atTop (P_top k)
  have hu := (hw.add he).div hd one_ne_zero
  rw [add_zero, div_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
    have hx' := zero_lt_one.trans hx
    have hl' := log_pos hx
    have hp := P_pos k hl
    refine (div_le_div_of_nonneg_right (count_bounds (k+1) hx hl).1 (mul_pos hx' hp).le).trans_eq ?_
    field_simp
  · filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1,
      hd.eventually (lt_mem_nhds zero_lt_one)] with x hx hl hpos
    have hx' := zero_lt_one.trans hx
    have hl' := log_pos hx
    have hp := P_pos k hl
    rw [Pi.div_apply, le_div_iff₀ hpos]
    calc
      _ = A (k+1) x * (log x - 2 * log (log x)) / (x * P k x) := by field_simp
      _ ≤ (W (k+1) x + x / log x) / (x * P k x) :=
        div_le_div_of_nonneg_right (count_bounds (k+1) hx hl).2 (mul_pos hx' hp).le
      _ = _ := by field_simp

end

theorem solution(k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun x : ℝ =>
        (Set.ncard {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n.primeFactorsList.length ≤ k} : ℝ)
          / (x / Real.log x
              * ∑ j ∈ Finset.range k, Real.log (Real.log x) ^ j / (j.factorial : ℝ)))
      Filter.atTop (nhds 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  refine (count_limit j).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have he : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ n.primeFactorsList.length ≤ j+1} =
      (S (j+1) x : Set ℕ) := Set.ext fun _ ↦ (mem_S hx).symm
  rw [he, Set.ncard_coe_finset]
  rfl