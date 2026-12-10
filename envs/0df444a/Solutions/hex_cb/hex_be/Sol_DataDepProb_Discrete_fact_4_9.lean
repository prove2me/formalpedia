-- Prove2me | solution 1 for DataDepProb.Discrete.fact_4_9
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:43:44.522002+00:00
-- url     : https://prove2.me/submissions/674a8d34-ba32-466e-9eb5-8ca7050cf89a

import Mathlib
import Definitions.hex_a9.hex_81.Def_DataDepProb_Discrete_Simplex
import Definitions.hex_1c.hex_67.Def_DataDepProb_Discrete_Divergence
import Definitions.hex_9a.hex_e6.Def_DataDepProb_Discrete_MW

/- Feldman, Kale, Majid and Talwar, Fact 4.9. We first prove the scalar
   exponential-moment bound, then treat densities and specialize to counting measure. -/
open MeasureTheory DataDepProb.Discrete Real
set_option maxHeartbeats 1200000

private lemma scalar_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    log (1-p+p*exp t) ≤ p*t+t^2/8 := by
  let Z := fun x : ℝ => 1-p+p*exp x
  have hz (x : ℝ) : 0 < Z x := by
    unfold Z
    rcases hp.eq_or_lt with h | h
    · rw [← h]; norm_num
    · exact add_pos_of_nonneg_of_pos (by linarith) (by positivity)
  have dz (x : ℝ) : HasDerivAt Z (p*exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul p).const_add _
  let g := fun x : ℝ => p*x+x^2/8-log (Z x)
  let h := fun x : ℝ => p+x/4-p*exp x/Z x
  have dg (x : ℝ) : HasDerivAt g (h x) x := by
    have id := hasDerivAt_id' x
    convert ((id.const_mul p).add ((id.pow 2).div_const 8)).sub
      ((dz x).log (hz x).ne') using 1 <;> first | rfl | norm_num [h] <;> ring
  have dh (x : ℝ) : HasDerivAt h
      (1/4 - (p*exp x*Z x-p*exp x*(p*exp x))/Z x^2) x := by
    convert (((hasDerivAt_id' x).div_const 4).const_add p).sub
      (((Real.hasDerivAt_exp x).const_mul p).div (dz x) (hz x).ne') using 1 <;> first | rfl | ring
  have mono := monotone_of_hasDerivAt_nonneg dh (by
    intro x
    dsimp only [Pi.zero_apply]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (pow_pos (hz x) 2)]
    linarith only [sq_nonneg (Z x - 2*p*exp x)])
  have h0 : h 0 = 0 := by simp [h,Z]
  have g0 : g 0 = 0 := by simp [g,Z]
  have gc : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  have goal : g 0 ≤ g t := by
    rcases le_total 0 t with ht | ht
    · have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ)) gc.continuousOn
        (fun x _ => (dg x).hasDerivWithinAt) (fun x hx =>
          h0.ge.trans (mono (show 0 ≤ x from interior_subset hx)))
      exact m (by simp) ht ht
    · have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (0:ℝ)) gc.continuousOn
        (fun x _ => (dg x).hasDerivWithinAt) (fun x hx =>
          (mono (show x ∈ Set.Iic (0:ℝ) from interior_subset hx)).trans h0.le)
      exact m ht (by simp) ht
  rw [g0] at goal
  exact sub_nonneg.mp goal

private lemma chord {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    exp (t*x) ≤ 1-x+x*exp t := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hx1) hx
    (sub_add_cancel 1 x)
  simpa [smul_eq_mul,mul_comm x t] using h


private lemma weighted_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r f : α → ℝ} (hr : Measurable r) (hf : Measurable f)
    (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∫ x, r x ∂μ = 1)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (fun x => r x * f x) μ ∧ (0 ≤ ∫ x, r x * f x ∂μ) ∧
      (∫ x, r x * f x ∂μ) ≤ 1 := by
  have hi := Integrable.of_integral_ne_zero (show (∫ x, r x ∂μ) ≠ 0 by rw [hr1]; norm_num)
  have hn (x) : 0 ≤ r x * f x := mul_nonneg (hr0 x) (hf01 x).1
  have hl (x) : r x * f x ≤ r x := mul_le_of_le_one_right (hr0 x) (hf01 x).2
  have h := hi.mono_nonneg (hr.mul hf).aestronglyMeasurable
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hl)
  exact ⟨h,integral_nonneg hn,(integral_mono h hi hl).trans hr1.le⟩

private lemma log_normalizer {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r f : α → ℝ} (hr : Measurable r) (hf : Measurable f)
    (hr0 : ∀ x, 0 < r x) (hr1 : ∫ x, r x ∂μ = 1)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (t : ℝ) :
    let Z := ∫ x, r x * exp (t*f x) ∂μ
    0 < Z ∧ log Z ≤ (∫ x, r x * f x ∂μ)*t + t^2 / 8 := by
  have hi := Integrable.of_integral_ne_zero (show (∫ x, r x ∂μ) ≠ 0 by rw [hr1]; norm_num)
  obtain ⟨hif,hp,hp1⟩ := weighted_int hr hf (fun x => (hr0 x).le) hr1 hf01
  have hub (x) : r x * exp (t*f x) ≤ r x - r x * f x + r x * f x * exp t := by
    refine (mul_le_mul_of_nonneg_left (chord (hf01 x).1 (hf01 x).2 t) (hr0 x).le).trans_eq ?_
    ring
  have hbound := (hi.sub hif).add (hif.mul_const (exp t))
  have hz : Integrable (fun x => r x * exp (t*f x)) μ :=
    hbound.mono_nonneg (hr.mul ((measurable_const.mul hf).exp)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => mul_nonneg (hr0 x).le (exp_pos _).le)
      (Filter.Eventually.of_forall hub)
  have low : 0 < ∫ x, r x * exp (t*f x) ∂μ := by
    have hlow (x) : r x * exp (-|t|) ≤ r x * exp (t*f x) := by
      apply mul_le_mul_of_nonneg_left _ (hr0 x).le
      apply exp_le_exp.mpr
      exact le_trans (neg_le_neg (mul_le_of_le_one_right (abs_nonneg t) (hf01 x).2))
        (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le t) (hf01 x).1)
    have h := integral_mono (hi.mul_const (exp (-|t|))) hz hlow
    rw [integral_mul_const,hr1,one_mul] at h
    exact (exp_pos _).trans_le h
  refine ⟨low, (Real.log_le_log low ?_).trans (scalar_bound hp hp1 t)⟩
  have h := integral_mono hz hbound hub
  erw [integral_add (hi.sub hif) (hif.mul_const _),integral_sub hi hif,
    integral_mul_const,hr1] at h
  exact h


private lemma density {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w r f : α → ℝ) (b η : ℝ) (hw : Measurable w) (hr : Measurable r) (hf : Measurable f)
    (hw0 : ∀ x, 0 ≤ w x) (hr0 : ∀ x, 0 < r x) (hw1 : ∫ x, w x ∂μ = 1)
    (hr1 : ∫ x, r x ∂μ = 1) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hkl : Integrable (fun x => w x * log (w x / r x)) μ) :
    klDensity μ w (mwDensity μ η r f b) ≤ klDensity μ w r
      + η * (b - ∫ x, r x * f x ∂μ) * (∫ x, r x * f x ∂μ - ∫ x, w x * f x ∂μ)
      + η^2 * (b - ∫ x, r x * f x ∂μ)^2 / 8 := by
  let m := ∫ x, r x * f x ∂μ
  let t := η*(b-m)
  let Z := ∫ x, r x * exp (t*f x) ∂μ
  obtain ⟨hz,hlog⟩ := log_normalizer hr hf hr0 hr1 hf01 t
  have nz : Z ≠ 0 := hz.ne'
  have hiw := Integrable.of_integral_ne_zero (show (∫ x, w x ∂μ) ≠ 0 by rw [hw1]; norm_num)
  have hwf := (weighted_int hw hf hw0 hw1 hf01).1
  have eq (x) : w x * log (w x / mwDensity μ η r f b x) =
      w x * log (w x / r x) - w x * f x * t + w x * log Z := by
    by_cases hx : w x = 0
    · simp [hx]
    change w x * log (w x / (r x * exp (t*f x) / Z)) = _
    have ne := mul_ne_zero (hr0 x).ne' (exp_pos (t*f x)).ne'
    rw [log_div hx (div_ne_zero ne nz),log_div ne nz,log_mul (hr0 x).ne' (exp_pos _).ne',
      log_exp,log_div hx (hr0 x).ne']
    ring
  unfold klDensity
  simp_rw [eq]
  erw [integral_add (hkl.sub (hwf.mul_const t)) (hiw.mul_const (log Z)),
    integral_sub hkl (hwf.mul_const t),integral_mul_const,integral_mul_const,hw1,one_mul]
  change log Z ≤ m*t + t^2/8 at hlog
  refine (add_le_add_right hlog _).trans_eq ?_
  unfold t m
  ring


theorem solution :
    (∀ (d : ℕ) (r f : Fin d → ℝ) (b η : ℝ), r ∈ simplex d → (∀ x, 0 < r x) →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 0 ≤ b → b ≤ 1 → 0 < η →
      (∀ w ∈ simplex d,
        kl w (mw η r f b) ≤ kl w r + η * (b - expect r f) * (expect r f - expect w f)
          + η ^ 2 * (b - expect r f) ^ 2 / 8) ∧
      (∀ D ∈ simplex d,
        ∑ y, D y * kl D (mw η r f (f y)) ≤ kl D r - η * (expect r f - expect D f) ^ 2
          + η ^ 2 / 8)) ∧
    ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) (w r f : α → ℝ) (b η : ℝ),
      Measurable w → Measurable r → Measurable f →
      (∀ x, 0 ≤ w x) → (∀ x, 0 < r x) → ∫ x, w x ∂μ = 1 → ∫ x, r x ∂μ = 1 →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 0 ≤ b → b ≤ 1 → 0 < η →
      Integrable (fun x => w x * Real.log (w x / r x)) μ →
      klDensity μ w (mwDensity μ η r f b) ≤ klDensity μ w r
        + η * (b - ∫ x, r x * f x ∂μ) * (∫ x, r x * f x ∂μ - ∫ x, w x * f x ∂μ)
        + η ^ 2 * (b - ∫ x, r x * f x ∂μ) ^ 2 / 8 := by
  constructor
  · intro d r f b η hr hr0 hf _ _ _
    have bound (c : ℝ) (w : Fin d → ℝ) (hw : w ∈ simplex d) :
        kl w (mw η r f c) ≤ kl w r + η * (c - expect r f) * (expect r f - expect w f)
          + η ^ 2 * (c - expect r f) ^ 2 / 8 := by
      have h := density Measure.count w r f c η (measurable_of_finite _)
        (measurable_of_finite _) (measurable_of_finite _) hw.1 hr0
        (by rw [integral_count]; exact hw.2) (by rw [integral_count]; exact hr.2)
        hf Integrable.of_finite
      simpa only [klDensity,mwDensity,integral_count,kl,mw,expect] using h
    refine ⟨bound b,?_⟩
    intro D hD
    let m := expect r f
    let a := expect D f
    have hm : 0 ≤ m ∧ m ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hr.1 i) (hf i).1
      · unfold m expect
        refine le_trans ?_ hr.2.le
        exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hr.1 i) (hf i).2
    calc
      _ ≤ ∑ y, (D y * (kl D r - η * m * (m-a) + η^2/8) +
          D y * f y * (η * (m-a))) := by
        apply Finset.sum_le_sum
        intro y _
        have he : (f y - m)^2 ≤ 1 := by
          nlinarith only [mul_nonneg (show 0 ≤ 1-(f y-m) by linarith [(hf y).2,hm.1])
            (show 0 ≤ 1+(f y-m) by linarith [(hf y).1,hm.2])]
        have h := bound (f y) D hD
        change kl D (mw η r f (f y)) ≤ kl D r + η * (f y - m) * (m-a) +
          η^2 * (f y - m)^2 / 8 at h
        refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg η))
            (by norm_num : (0:ℝ) ≤ 8)) _)) (hD.1 y)).trans_eq ?_
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hD.2]
        change 1 * (kl D r - η*m*(m-a) + η^2/8) + a * (η*(m-a)) =
          kl D r - η * (m-a)^2 + η^2/8
        ring
  · intro α _ μ w r f b η hw hr hf hw0 hr0 hw1 hr1 hf01 _ _ _ hkl
    exact density μ w r f b η hw hr hf hw0 hr0 hw1 hr1 hf01 hkl

