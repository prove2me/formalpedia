-- Prove2me | solution 1 for IncentInfoAcq.affine_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:37:47.038088+00:00
-- url     : https://prove2.me/submissions/19e8158f-04e7-488f-b939-c59865e0ffee

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
open IncentInfoAcq MeasureTheory Set Filter Topology

/-- Indicator of the annulus `a₁ ≤ |x| ≤ a₂`. -/
noncomputable def ann (a1 a2 : ℝ) (x : ℝ) : ℝ := if a1 ≤ |x| ∧ |x| ≤ a2 then 1 else 0

/-! ### Helpers (T3N_1) -/

lemma T3N_1_cdf_hasDerivAt {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

lemma T3N_1_cdf_sub {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (a b : ℝ) :
    cdf ϕ b - cdf ϕ a = ∫ y in a..b, ϕ y :=
  intervalIntegral.integral_Iic_sub_Iic hϕ.2.2.1.integrableOn hϕ.2.2.1.integrableOn

lemma T3N_1_int_g {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {l u : ℝ}
    (hlu : l ≤ u) :
    ∫ x in Ioc l u, μ * ϕ (μ * x) = cdf ϕ (μ * u) - cdf ϕ (μ * l) := by
  rw [← intervalIntegral.integral_of_le hlu, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, T3N_1_cdf_sub hϕ]

/-- The payoff of an annulus indicator under report displacement `b`. -/
lemma ann_payoff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {a1 a2 : ℝ}
    (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (b : ℝ) :
    reportPayoff ϕ μ (ann a1 a2) b =
      cdf ϕ (μ * (b + a2)) - cdf ϕ (μ * (b + a1)) + cdf ϕ (μ * (b - a1)) - cdf ϕ (μ * (b - a2)) := by
  have hi := hϕ.2.2.1
  set g : ℝ → ℝ := fun x => μ * ϕ (μ * x) with hgdef
  have hg : Integrable g := (hi.comp_mul_left' hμ.ne').const_mul μ
  have hpt : (fun x => ann a1 a2 (x - b) * sigDens ϕ x 0 μ) =
      fun x => (Icc (b - a2) (b + a2)).indicator g x - (Ioo (b - a1) (b + a1)).indicator g x := by
    funext x
    have h1 : (|x - b| ≤ a2) ↔ x ∈ Icc (b - a2) (b + a2) := by
      rw [abs_le, mem_Icc]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have h2 : (|x - b| < a1) ↔ x ∈ Ioo (b - a1) (b + a1) := by
      rw [abs_lt, mem_Ioo]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    simp only [ann, sigDens, sub_zero, indicator, hgdef]
    by_cases hA : |x - b| ≤ a2 <;> by_cases hB : |x - b| < a1
    · have hB' := h2.mp hB; have hA' := h1.mp hA
      rw [if_neg (by intro h; linarith [h.1]), if_pos hA', if_pos hB']; ring
    · have hB' : x ∉ Ioo (b - a1) (b + a1) := fun h => hB (h2.mpr h)
      rw [if_pos ⟨not_lt.mp hB, hA⟩, if_pos (h1.mp hA), if_neg hB']; ring
    · exact absurd (hB.le.trans h12) hA
    · have hA' : x ∉ Icc (b - a2) (b + a2) := fun h => hA (h1.mpr h)
      have hB' : x ∉ Ioo (b - a1) (b + a1) := fun h => hB (h2.mpr h)
      rw [if_neg (fun h => hA h.2), if_neg hA', if_neg hB']; ring
  unfold reportPayoff
  rw [hpt, integral_sub (hg.indicator measurableSet_Icc) (hg.indicator measurableSet_Ioo),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioo,
    integral_Icc_eq_integral_Ioc, ← integral_Ioc_eq_integral_Ioo,
    T3N_1_int_g hϕ hμ (by linarith), T3N_1_int_g hϕ hμ (by linarith)]
  ring
noncomputable def tpert (r a1 a2 b1 b2 ε κ : ℝ) (x : ℝ) : ℝ :=
  cutoff r x - ε * ann a1 a2 x + ε * κ * ann b1 b2 x

/-! ### Basic helpers -/

lemma T3N_2_cdf_deriv {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

lemma T3N_2_cdf_neg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) :
    cdf ϕ (-z) = 1 - cdf ϕ z := by
  obtain ⟨_, _, hi, hmass, he, _⟩ := hϕ
  have hr := integral_comp_neg_Ioi z ϕ
  simp only [he] at hr
  unfold cdf
  rw [← hr]
  have := intervalIntegral.integral_Iic_add_Ioi (b := z) hi.integrableOn hi.integrableOn
  linarith

lemma T3N_2_cdf_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : cdf ϕ 0 = 1 / 2 := by
  have := T3N_2_cdf_neg hϕ 0
  simp only [neg_zero] at this
  linarith

lemma T3N_2_cdf_mono {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Monotone (cdf ϕ) :=
  monotone_of_deriv_nonneg (fun x => (T3N_2_cdf_deriv hϕ x).differentiableAt)
    (fun x => by rw [(T3N_2_cdf_deriv hϕ x).deriv]; exact hϕ.2.1 x)

lemma T3N_2_cdf_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) : 0 ≤ cdf ϕ z :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => hϕ.2.1 x)

lemma T3N_2_cdf_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) : cdf ϕ z ≤ 1 := by
  have h1 := T3N_2_cdf_neg hϕ z
  have h2 := T3N_2_cdf_nonneg hϕ (-z)
  linarith

lemma T3N_2_phi_le_of_abs_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {x y : ℝ} (h : |x| ≤ |y|) :
    ϕ y ≤ ϕ x := by
  have ha (z : ℝ) : ϕ |z| = ϕ z := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, hϕ.2.2.2.2.1]
  rw [← ha x, ← ha y]
  exact hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h

/-- Uniform gap in the unperturbed cutoff objective away from unit precision. -/
lemma T3N_2_lip {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (R : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ u ∈ Icc (-R) R, ∀ w ∈ Icc (-R) R, |ϕ u - ϕ w| ≤ L * |u - w| := by
  have hcd : Continuous (deriv ϕ) := hϕ.1.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hcd.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u hu w hw => ?_⟩
  have hdiff : ∀ x, DifferentiableAt ℝ ϕ x := fun x => (hϕ.1.differentiable one_ne_zero) x
  have := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (f := ϕ) (C := max C 0)
    (fun x _ => hdiff x) (fun x hx => (hC x hx).trans (le_max_left _ _)) hw hu
  simpa [Real.norm_eq_abs] using this

/-- Monotonicity from a nonnegative derivative on an interval. -/
lemma T3N_2_le_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
      exact hn x (Ioo_subset_Icc_self hx)
  exact hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- Strict slope of `ϕ` near a point where `ϕ' < 0`. -/
lemma T3N_2_slope {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r : ℝ} (hd : deriv ϕ r < 0) :
    ∃ ρ c0, 0 < ρ ∧ 0 < c0 ∧ ∀ z1 z2, r - ρ ≤ z1 → z1 ≤ z2 → z2 ≤ r + ρ →
      ϕ z2 ≤ ϕ z1 - c0 * (z2 - z1) := by
  have hcd : Continuous (deriv ϕ) := hϕ.1.continuous_deriv le_rfl
  set c0 := -deriv ϕ r / 2 with hc0
  have hc0pos : 0 < c0 := by rw [hc0]; linarith
  have hev : ∀ᶠ z in 𝓝 r, deriv ϕ z < -c0 := by
    apply hcd.continuousAt.eventually_lt continuousAt_const
    rw [hc0]; linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ / 2, c0, by positivity, hc0pos, fun z1 z2 h1 h12 h2 => ?_⟩
  have hdiff : ∀ x, HasDerivAt ϕ (deriv ϕ x) x := fun x =>
    ((hϕ.1.differentiable one_ne_zero) x).hasDerivAt
  have := T3N_2_le_of_deriv (f := fun z => - ϕ z - c0 * z) (f' := fun z => -deriv ϕ z - c0)
    h12 (fun x _ => ((hdiff x).neg).sub ((hasDerivAt_id x).const_mul c0) |>.congr_deriv
      (by simp)) (fun x hx => by
        have : dist x r < ρ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
        have := hball this
        linarith)
  linarith

/-! ### Explicit payoffs -/

/-- Payoff of the annulus `a₁ ≤ |x| ≤ a₂` under precision `μ` and report displacement `b`. -/
noncomputable def T3N_2_Q (ϕ : ℝ → ℝ) (μ b a1 a2 : ℝ) : ℝ :=
  cdf ϕ (μ * (b + a2)) - cdf ϕ (μ * (b + a1)) + cdf ϕ (μ * (b - a1)) - cdf ϕ (μ * (b - a2))

lemma T3N_2_Q_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ b a1 a2 : ℝ} (hμ : 0 ≤ μ)
    (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) : 0 ≤ T3N_2_Q ϕ μ b a1 a2 := by
  unfold T3N_2_Q
  have m := T3N_2_cdf_mono hϕ
  have h1 := m (mul_le_mul_of_nonneg_left (show b + a1 ≤ b + a2 by linarith) hμ)
  have h2 := m (mul_le_mul_of_nonneg_left (show b - a2 ≤ b - a1 by linarith) hμ)
  linarith

lemma T3N_2_Q_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ b a1 a2 : ℝ} (hμ : 0 ≤ μ)
    (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) : T3N_2_Q ϕ μ b a1 a2 ≤ 1 := by
  unfold T3N_2_Q
  have m := T3N_2_cdf_mono hϕ
  have h1 := m (mul_le_mul_of_nonneg_left (show b - a1 ≤ b + a1 by linarith) hμ)
  have h3 := T3N_2_cdf_le_one hϕ (μ * (b + a2))
  have h4 := T3N_2_cdf_nonneg hϕ (μ * (b - a2))
  linarith

lemma T3N_2_Q_neg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ b a1 a2 : ℝ) :
    T3N_2_Q ϕ μ (-b) a1 a2 = T3N_2_Q ϕ μ b a1 a2 := by
  unfold T3N_2_Q
  have e1 : μ * (-b + a2) = -(μ * (b - a2)) := by ring
  have e2 : μ * (-b + a1) = -(μ * (b - a1)) := by ring
  have e3 : μ * (-b - a1) = -(μ * (b + a1)) := by ring
  have e4 : μ * (-b - a2) = -(μ * (b + a2)) := by ring
  rw [e1, e2, e3, e4, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ]
  ring

lemma T3N_2_Q_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ a1 a2 : ℝ) :
    T3N_2_Q ϕ μ 0 a1 a2 = 2 * (cdf ϕ (μ * a2) - cdf ϕ (μ * a1)) := by
  unfold T3N_2_Q
  have e1 : μ * (0 - a1) = -(μ * a1) := by ring
  have e2 : μ * (0 - a2) = -(μ * a2) := by ring
  rw [e1, e2, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ]
  simp only [zero_add]
  ring

lemma T3N_2_Q_deriv_b {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ b a1 a2 : ℝ) :
    HasDerivAt (fun b => T3N_2_Q ϕ μ b a1 a2)
      (μ * (ϕ (μ * (b + a2)) - ϕ (μ * (b + a1)) + ϕ (μ * (b - a1)) - ϕ (μ * (b - a2)))) b := by
  unfold T3N_2_Q
  have d (a : ℝ) (s : ℝ) : HasDerivAt (fun b => cdf ϕ (μ * (b + s * a))) (ϕ (μ * (b + s * a)) * μ) b := by
    have := (T3N_2_cdf_deriv hϕ (μ * (b + s * a))).comp b
      (((hasDerivAt_id b).add_const (s * a)).const_mul μ)
    exact this.congr_deriv (by simp)
  have h1 := d a2 1
  have h2 := d a1 1
  have h3 := d a1 (-1)
  have h4 := d a2 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2 h3 h4
  exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)

lemma T3N_2_Q_deriv_mu {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ a1 a2 : ℝ) :
    HasDerivAt (fun μ => 2 * (cdf ϕ (μ * a2) - cdf ϕ (μ * a1)))
      (2 * (a2 * ϕ (μ * a2) - a1 * ϕ (μ * a1))) μ := by
  have d (a : ℝ) : HasDerivAt (fun μ => cdf ϕ (μ * a)) (ϕ (μ * a) * a) μ := by
    have := (T3N_2_cdf_deriv hϕ (μ * a)).comp μ ((hasDerivAt_id μ).mul_const a)
    exact this.congr_deriv (by simp)
  exact (((d a2).sub (d a1)).const_mul 2).congr_deriv (by ring)

lemma T3N_2_sig_int {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x => sigDens ϕ x 0 μ) := by
  have := (hϕ.2.2.1.comp_mul_left' hμ.ne').const_mul μ
  simpa [sigDens] using this

lemma T3N_2_ann_meas (a1 a2 : ℝ) : Measurable (ann a1 a2) := by
  unfold ann
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

lemma T3N_2_int_shift {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (b : ℝ) :
    Integrable (fun x => g (x - b) * sigDens ϕ x 0 μ) :=
  (T3N_2_sig_int hϕ hμ).bdd_mul (c := 1) ((hg.comp (measurable_id.sub_const b)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb (x - b))

lemma T3N_2_ann_abs (a1 a2 x : ℝ) : |ann a1 a2 x| ≤ 1 := by
  unfold ann; split_ifs <;> simp

lemma T3N_2_cutoff_eq_ann (r : ℝ) : cutoff r = ann 0 r := by
  funext x; simp [cutoff, ann, abs_nonneg]

/-- The payoff of the perturbed transfer, explicitly. -/
lemma T3N_2_payoff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {r a1 a2 b1 b2 : ℝ}
    (hr : 0 ≤ r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ a2) (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2) (ε κ b : ℝ) :
    reportPayoff ϕ μ (tpert r a1 a2 b1 b2 ε κ) b =
      T3N_2_Q ϕ μ b 0 r - ε * T3N_2_Q ϕ μ b a1 a2 + ε * κ * T3N_2_Q ϕ μ b b1 b2 := by
  have i0 := T3N_2_int_shift hϕ hμ (T3N_2_ann_meas 0 r) (T3N_2_ann_abs 0 r) b
  have i1 := T3N_2_int_shift hϕ hμ (T3N_2_ann_meas a1 a2) (T3N_2_ann_abs a1 a2) b
  have i2 := T3N_2_int_shift hϕ hμ (T3N_2_ann_meas b1 b2) (T3N_2_ann_abs b1 b2) b
  have e0 := ann_payoff hϕ hμ le_rfl hr b
  have e1 := ann_payoff hϕ hμ ha1 ha1r b
  have e2 := ann_payoff hϕ hμ hb1 hb12 b
  unfold reportPayoff at e0 e1 e2 ⊢
  unfold T3N_2_Q
  rw [← e0, ← e1, ← e2]
  have : (fun x => tpert r a1 a2 b1 b2 ε κ (x - b) * sigDens ϕ x 0 μ) =
      fun x => (ann 0 r (x - b) * sigDens ϕ x 0 μ - ε * (ann a1 a2 (x - b) * sigDens ϕ x 0 μ))
        + ε * κ * (ann b1 b2 (x - b) * sigDens ϕ x 0 μ) := by
    funext x; simp only [tpert, T3N_2_cutoff_eq_ann]; ring
  rw [this, integral_add (f := fun x => ann 0 r (x - b) * sigDens ϕ x 0 μ -
      ε * (ann a1 a2 (x - b) * sigDens ϕ x 0 μ)) (i0.sub (i1.const_mul ε)) (i2.const_mul (ε * κ)),
    integral_sub (f := fun x => ann 0 r (x - b) * sigDens ϕ x 0 μ) i0 (i1.const_mul ε),
    integral_const_mul, integral_const_mul]

/-- Antitonicity from a nonpositive derivative on an interval. -/
lemma T3N_2_ge_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Icc a b, f' x ≤ 0) : f b ≤ f a := by
  have := T3N_2_le_of_deriv (f := fun x => -f x) (f' := fun x => -f' x) hab
    (fun x hx => (hd x hx).neg) (fun x hx => by linarith [hn x hx])
  linarith

lemma T3N_2_phi_even_mul {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ a b : ℝ) :
    ϕ (μ * (b - a)) = ϕ (μ * (a - b)) := by
  rw [show μ * (b - a) = -(μ * (a - b)) by ring, hϕ.2.2.2.2.1]

/-- The cutoff part of the payoff is maximized by truthful reporting, at every precision. -/
lemma T3N_2_C_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r)
    {b1 b2 : ℝ} (h0 : 0 ≤ b1) (h12 : b1 ≤ b2) :
    T3N_2_Q ϕ μ b2 0 r ≤ T3N_2_Q ϕ μ b1 0 r := by
  apply T3N_2_ge_of_deriv h12 (fun x _ => T3N_2_Q_deriv_b hϕ μ x 0 r)
  intro x hx
  have hx0 : 0 ≤ x := h0.trans hx.1
  have : ϕ (μ * (x + r)) ≤ ϕ (μ * (x - r)) := by
    apply T3N_2_phi_le_of_abs_le hϕ
    rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg μ)
    rw [abs_le]; constructor <;> [skip; skip] <;>
      cases abs_cases (x + r) <;> cases abs_cases (x - r) <;> linarith
  simp only [add_zero, sub_zero]
  nlinarith

lemma T3N_2_C_le_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r)
    (b : ℝ) : T3N_2_Q ϕ μ b 0 r ≤ T3N_2_Q ϕ μ 0 0 r := by
  rcases le_total 0 b with hb | hb
  · exact T3N_2_C_le hϕ hμ hr le_rfl hb
  · rw [← T3N_2_Q_neg hϕ μ b]
    exact T3N_2_C_le hϕ hμ hr le_rfl (by linarith)

/-- Payoff in `b` of the perturbed transfer. -/
noncomputable def T3N_2_P (ϕ : ℝ → ℝ) (r a1 a2 b1 b2 ε κ μ b : ℝ) : ℝ :=
  T3N_2_Q ϕ μ b 0 r - ε * T3N_2_Q ϕ μ b a1 a2 + ε * κ * T3N_2_Q ϕ μ b b1 b2

/-- Truthful reporting near the target precision (Step 4 of the paper, in the report direction). -/
lemma T3N_2_truthful_window {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ)
    {r a1 a2 b1 b2 ε κ μ ρ c0 L R β : ℝ} (hr : 0 < r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ a2)
    (ha2r : a2 ≤ r) (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2) (hrb2 : r ≤ b2) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hκ : 0 ≤ κ)
    (hμ : 0 < μ) (hc0 : 0 < c0)
    (hslope : ∀ z1 z2, r - ρ ≤ z1 → z1 ≤ z2 → z2 ≤ r + ρ → ϕ z2 ≤ ϕ z1 - c0 * (z2 - z1))
    (hL : ∀ u ∈ Icc (-R) R, ∀ w ∈ Icc (-R) R, |ϕ u - ϕ w| ≤ L * |u - w|) (hβ : 0 < β)
    (hwin : ∀ b ∈ Icc 0 β, r - ρ ≤ μ * (r - b) ∧ μ * (r + b) ≤ r + ρ)
    (hRw : ∀ b ∈ Icc 0 β, ∀ a, 0 ≤ a → a ≤ b2 →
      μ * (a + b) ∈ Icc (-R) R ∧ μ * (a - b) ∈ Icc (-R) R)
    (hεb : ε * (L * (2 + 2 * κ)) ≤ c0) (hεg : ε * (1 + κ) ≤ c0 * μ ^ 2 * β ^ 2) (b : ℝ) :
    T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ 0 := by
  -- symmetry
  have hsym : ∀ b, T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ (-b) = T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ b := by
    intro b; unfold T3N_2_P; rw [T3N_2_Q_neg hϕ, T3N_2_Q_neg hϕ, T3N_2_Q_neg hϕ]
  -- bounds on the differences `D a = ϕ(μ(b+a)) - ϕ(μ(b-a))`
  have hD : ∀ b ∈ Icc 0 β, ∀ a, 0 ≤ a → a ≤ b2 →
      |ϕ (μ * (b + a)) - ϕ (μ * (b - a))| ≤ L * (2 * (μ * b)) := by
    intro b hb a ha0 hab
    rw [T3N_2_phi_even_mul hϕ, add_comm b a]
    obtain ⟨h1, h2⟩ := hRw b hb a ha0 hab
    have := hL _ h1 _ h2
    rwa [show μ * (a + b) - μ * (a - b) = 2 * (μ * b) by ring,
      abs_of_nonneg (a := 2 * (μ * b)) (mul_nonneg zero_le_two (mul_nonneg hμ.le hb.1))] at this
  have hDr : ∀ b ∈ Icc 0 β, ϕ (μ * (b + r)) - ϕ (μ * (b - r)) ≤ -(c0 * (2 * (μ * b))) := by
    intro b hb
    rw [T3N_2_phi_even_mul hϕ, add_comm b r]
    obtain ⟨h1, h2⟩ := hwin b hb
    have := hslope (μ * (r - b)) (μ * (r + b)) h1
      (mul_le_mul_of_nonneg_left (by linarith [hb.1]) hμ.le) h2
    have e : μ * (r + b) - μ * (r - b) = 2 * (μ * b) := by ring
    rw [e] at this; linarith
  have hderiv : ∀ x, HasDerivAt (fun b => T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ b)
      (μ * (ϕ (μ * (x + r)) - ϕ (μ * (x + 0)) + ϕ (μ * (x - 0)) - ϕ (μ * (x - r))) -
        ε * (μ * (ϕ (μ * (x + a2)) - ϕ (μ * (x + a1)) + ϕ (μ * (x - a1)) - ϕ (μ * (x - a2)))) +
        ε * κ * (μ * (ϕ (μ * (x + b2)) - ϕ (μ * (x + b1)) + ϕ (μ * (x - b1)) -
          ϕ (μ * (x - b2))))) x := by
    intro x
    unfold T3N_2_P
    exact (((T3N_2_Q_deriv_b hϕ μ x 0 r).sub ((T3N_2_Q_deriv_b hϕ μ x a1 a2).const_mul ε)).add
      ((T3N_2_Q_deriv_b hϕ μ x b1 b2).const_mul (ε * κ)))
  -- the derivative of the cutoff part
  have hCd : ∀ x, HasDerivAt (fun b => T3N_2_Q ϕ μ b 0 r)
      (μ * (ϕ (μ * (x + r)) - ϕ (μ * (x - r)))) x := by
    intro x
    exact (T3N_2_Q_deriv_b hϕ μ x 0 r).congr_deriv (by simp only [add_zero, sub_zero]; ring)
  -- small displacements
  have hsmall : ∀ b ∈ Icc 0 β, T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ 0 := by
    intro b hb
    apply T3N_2_ge_of_deriv hb.1 (fun x _ => hderiv x)
    intro x hx
    have hxb : x ∈ Icc 0 β := ⟨hx.1, hx.2.trans hb.2⟩
    have dr := hDr x hxb
    have d1 := hD x hxb a1 ha1 (ha1r.trans (ha2r.trans hrb2))
    have d2 := hD x hxb b1 hb1 hb12
    have d3 := hD x hxb b2 (hb1.trans hb12) le_rfl
    have hmx : 0 ≤ μ * x := mul_nonneg hμ.le hxb.1
    have da := hD x hxb a2 (ha1.trans ha1r) (ha2r.trans hrb2)
    have ia := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans da) hε
    have i2 : ε * (ϕ (μ * (x + a1)) - ϕ (μ * (x - a1))) ≤ ε * (L * (2 * (μ * x))) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans d1) hε
    have i3 : ε * κ * (ϕ (μ * (x + b2)) - ϕ (μ * (x - b2))) ≤ ε * κ * (L * (2 * (μ * x))) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans d3) (mul_nonneg hε hκ)
    have i4 : ε * κ * (-(ϕ (μ * (x + b1)) - ϕ (μ * (x - b1)))) ≤ ε * κ * (L * (2 * (μ * x))) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans d2) (mul_nonneg hε hκ)
    have hneg := mul_le_mul_of_nonneg_right hεb (show 0 ≤ 2 * (μ*x) by positivity)
    have hin : (ϕ (μ * (x+r)) - ϕ (μ * (x-r))) -
        ε * (ϕ (μ * (x+a2)) - ϕ (μ * (x+a1)) + ϕ (μ * (x-a1)) - ϕ (μ * (x-a2))) +
        ε*κ*(ϕ (μ*(x+b2)) - ϕ (μ*(x+b1)) + ϕ (μ*(x-b1)) - ϕ (μ*(x-b2))) ≤ 0 := by
      linarith only [hneg,dr,i2,i3,i4,ia]
    have := mul_nonpos_of_nonneg_of_nonpos hμ.le hin
    simp only [add_zero,sub_zero]
    linarith only [this]
  -- large displacements
  have hlarge : ∀ b, β ≤ b → T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ 0 := by
    intro b hb
    have qa := T3N_2_Q_nonneg hϕ (b := b) hμ.le ha1 ha1r
    have qb := T3N_2_Q_le_one hϕ (b := b) hμ.le hb1 hb12
    have qa0 := T3N_2_Q_le_one hϕ (b := 0) hμ.le ha1 ha1r
    have qb0 := T3N_2_Q_nonneg hϕ (b := 0) hμ.le hb1 hb12
    have c1 := T3N_2_C_le hϕ hμ hr.le hβ.le hb
    have c2 : T3N_2_Q ϕ μ β 0 r + c0 * μ ^ 2 * β ^ 2 ≤ T3N_2_Q ϕ μ 0 0 r + c0 * μ ^ 2 * 0 ^ 2 := by
      apply T3N_2_ge_of_deriv (f := fun b => T3N_2_Q ϕ μ b 0 r + c0 * μ ^ 2 * b ^ 2) hβ.le
        (fun x _ => (hCd x).add (((hasDerivAt_pow 2 x).const_mul (c0 * μ ^ 2))))
      intro x hx
      have dr := hDr x hx
      have : μ * (ϕ (μ * (x + r)) - ϕ (μ * (x - r))) ≤ μ * (-(c0 * (2 * (μ * x)))) :=
        mul_le_mul_of_nonneg_left dr hμ.le
      norm_num
      nlinarith [this]
    have m1 : ε * T3N_2_Q ϕ μ b a1 a2 ≥ 0 := mul_nonneg hε qa
    have m2 : ε * κ * T3N_2_Q ϕ μ b b1 b2 ≤ ε * κ := by
      have := mul_le_mul_of_nonneg_left qb (mul_nonneg hε hκ); linarith
    have m3 : ε * T3N_2_Q ϕ μ 0 a1 a2 ≤ ε := by
      have := mul_le_mul_of_nonneg_left qa0 hε; linarith
    have m4 : ε * κ * T3N_2_Q ϕ μ 0 b1 b2 ≥ 0 := mul_nonneg (mul_nonneg hε hκ) qb0
    unfold T3N_2_P
    nlinarith
  rcases le_total 0 b with hb0 | hb0
  · rcases le_total b β with hbβ | hbβ
    · exact hsmall b ⟨hb0, hbβ⟩
    · exact hlarge b hbβ
  · rw [← hsym b]
    rcases le_total (-b) β with hbβ | hbβ
    · exact hsmall (-b) ⟨by linarith, hbβ⟩
    · exact hlarge (-b) hbβ

/-- Uniform gap in the unperturbed cutoff objective away from unit precision. -/
lemma T3N_2_g0_gap {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r k ρ c0 δ μ : ℝ} (hr : 0 < r)
    (hk : k = 2 * r * ϕ r)
    (hslope : ∀ z1 z2, r - ρ ≤ z1 → z1 ≤ z2 → z2 ≤ r + ρ → ϕ z2 ≤ ϕ z1 - c0 * (z2 - z1))
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδr : r * δ ≤ ρ) (hμ : 0 ≤ μ) (hout : μ ≤ 1 - δ ∨ 1 + δ ≤ μ) :
    T3N_2_Q ϕ μ 0 0 r - k * μ + c0 * r ^ 2 * δ ^ 2 ≤ T3N_2_Q ϕ 1 0 0 r - k * 1 := by
  have hg : ∀ x, HasDerivAt (fun μ => T3N_2_Q ϕ μ 0 0 r - k * μ)
      (2 * (r * ϕ (x * r) - 0 * ϕ (x * 0)) - k * 1) x := by
    intro x
    have hF : (fun μ => T3N_2_Q ϕ μ 0 0 r - k * μ) =
        fun μ => 2 * (cdf ϕ (μ * r) - cdf ϕ (μ * 0)) - k * μ := by
      funext μ; simp only [T3N_2_Q_zero hϕ]
    rw [hF]
    exact (T3N_2_Q_deriv_mu hϕ x 0 r).sub ((hasDerivAt_id' x).const_mul k)
  have hh : ∀ x, HasDerivAt
      (fun μ => T3N_2_Q ϕ μ 0 0 r - k * μ + c0 * r ^ 2 * ((μ - 1) * (μ - 1)))
      (2 * (r * ϕ (x * r) - 0 * ϕ (x * 0)) - k * 1 + c0 * r ^ 2 * (1 * (x - 1) + (x - 1) * 1)) x :=
    fun x => (hg x).add ((((hasDerivAt_id' x).sub_const 1).mul
      ((hasDerivAt_id' x).sub_const 1)).const_mul (c0 * r ^ 2))
  have hρ : 0 ≤ ρ := le_trans (mul_nonneg hr.le hδ) hδr
  have gl : T3N_2_Q ϕ (1 - δ) 0 0 r - k * (1 - δ) + c0 * r ^ 2 * δ ^ 2 ≤
      T3N_2_Q ϕ 1 0 0 r - k * 1 := by
    have := T3N_2_le_of_deriv (by linarith : 1 - δ ≤ 1) (fun x _ => hh x) (by
      intro x hx
      have s1 : r - ρ ≤ x * r := by
        have := mul_nonneg hr.le (sub_nonneg.2 hx.1); nlinarith
      have s2 : x * r ≤ r := mul_le_of_le_one_left hr.le hx.2
      have hs := hslope (x * r) r s1 s2 (by linarith)
      have := mul_le_mul_of_nonneg_left (show c0 * (r - x * r) ≤ ϕ (x * r) - ϕ r by linarith)
        (by positivity : (0:ℝ) ≤ 2 * r)
      rw [hk]; linarith)
    beta_reduce at this
    linarith
  have gr : T3N_2_Q ϕ (1 + δ) 0 0 r - k * (1 + δ) + c0 * r ^ 2 * δ ^ 2 ≤
      T3N_2_Q ϕ 1 0 0 r - k * 1 := by
    have := T3N_2_ge_of_deriv (by linarith : 1 ≤ 1 + δ) (fun x _ => hh x) (by
      intro x hx
      have s1 : x * r ≤ r + ρ := by
        have := mul_nonneg hr.le (sub_nonneg.2 hx.2); nlinarith
      have s2 : r ≤ x * r := le_mul_of_one_le_left hr.le hx.1
      have hs := hslope r (x * r) (by linarith) s2 s1
      have := mul_le_mul_of_nonneg_left (show ϕ (x * r) - ϕ r ≤ -(c0 * (x * r - r)) by linarith)
        (by positivity : (0:ℝ) ≤ 2 * r)
      rw [hk]; linarith)
    beta_reduce at this
    linarith
  rcases hout with h | h
  · have := T3N_2_le_of_deriv h (fun x _ => hg x) (by
      intro x hx
      have hx0 : 0 ≤ x := hμ.trans hx.1
      have : ϕ r ≤ ϕ (x * r) := T3N_2_phi_le_of_abs_le hϕ (by
        rw [abs_of_nonneg (mul_nonneg hx0 hr.le), abs_of_pos hr]
        exact mul_le_of_le_one_left hr.le (by linarith [hx.2]))
      rw [hk]; nlinarith)
    beta_reduce at this
    linarith
  · have := T3N_2_ge_of_deriv h (fun x _ => hg x) (by
      intro x hx
      have : ϕ (x * r) ≤ ϕ r := T3N_2_phi_le_of_abs_le hϕ (by
        rw [abs_of_pos hr, abs_of_nonneg (mul_nonneg (by linarith [hx.1]) hr.le)]
        exact le_mul_of_one_le_left hr.le (by linarith [hx.1]))
      rw [hk]; nlinarith)
    beta_reduce at this
    linarith

lemma T3N_2_admissible {r a1 a2 b1 b2 ε κ : ℝ} (hr : 0 ≤ r) (hrb1 : r < b1)
    (ha2r : a2 ≤ r) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεκ : 0 ≤ ε * κ) (hεκ1 : ε * κ ≤ 1) :
    IsAdmissible (tpert r a1 a2 b1 b2 ε κ) := by
  have annb : ∀ a b x, 0 ≤ ann a b x ∧ ann a b x ≤ 1 := by
    intro a b x; unfold ann; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · show Measurable (fun x => cutoff r x - ε * ann a1 a2 x + ε * κ * ann b1 b2 x)
    rw [T3N_2_cutoff_eq_ann]
    exact ((T3N_2_ann_meas 0 r).sub ((T3N_2_ann_meas a1 a2).const_mul ε)).add
      ((T3N_2_ann_meas b1 b2).const_mul (ε * κ))
  · intro x
    by_cases h : |x| ≤ r
    · have h3 : ann b1 b2 x = 0 := by
        unfold ann; rw [if_neg]; intro h'; linarith [h'.1]
      obtain ⟨p0, p1⟩ := annb a1 a2 x
      have := mul_le_mul_of_nonneg_left p1 hε
      have := mul_nonneg hε p0
      simp only [tpert, cutoff, if_pos h, h3]
      constructor <;> nlinarith
    · have h1 : ann a1 a2 x = 0 := by
        unfold ann; rw [if_neg]; intro h'; exact h (h'.2.trans ha2r)
      obtain ⟨p0, p1⟩ := annb b1 b2 x
      have := mul_le_mul_of_nonneg_left p1 hεκ
      have := mul_nonneg hεκ p0
      simp only [tpert, cutoff, if_neg h, h1]
      constructor <;> nlinarith
  · apply HasCompactSupport.is_zero_at_infty
    apply HasCompactSupport.intro (isCompact_Icc (a := -max r b2) (b := max r b2))
    intro x hx
    have hx' : max r b2 < |x| := by
      by_contra hc; push Not at hc
      exact hx (abs_le.1 hc)
    have h1 : ¬ |x| ≤ r := by intro h; linarith [le_max_left r b2]
    simp only [tpert, cutoff, ann, if_neg h1]
    rw [if_neg (fun h => h1 (h.2.trans ha2r)), if_neg (fun h => by linarith [h.2, le_max_right r b2])]
    ring

lemma T3N_2_E_window {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r a1 a2 b1 b2 ε κ : ℝ} (hμ : 0 < μ)
    (hr : 0 ≤ r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ a2) (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2)
    (htr : ∀ b, T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ 0) :
    E ϕ μ (tpert r a1 a2 b1 b2 ε κ) = T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ 0 := by
  rw [E, if_pos hμ]
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, T3N_2_payoff hϕ hμ hr ha1 ha1r hb1 hb12 ε κ 0⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  beta_reduce
  rw [T3N_2_payoff hϕ hμ hr ha1 ha1r hb1 hb12 ε κ b]
  exact htr b

lemma T3N_2_E_upper {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r a1 a2 b1 b2 ε κ : ℝ} (hμ : 0 ≤ μ)
    (hr : 0 ≤ r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ a2) (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2)
    (hε : 0 ≤ ε) (hεκ : 0 ≤ ε * κ) :
    E ϕ μ (tpert r a1 a2 b1 b2 ε κ) ≤ T3N_2_Q ϕ μ 0 0 r + ε * κ := by
  rcases hμ.lt_or_eq with hμ | hμ
  · rw [E, if_pos hμ]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨b, rfl⟩
    beta_reduce
    rw [T3N_2_payoff hϕ hμ hr ha1 ha1r hb1 hb12 ε κ b]
    have q1 := T3N_2_Q_nonneg hϕ (b := b) hμ.le ha1 ha1r
    have q2 := T3N_2_Q_le_one hϕ (b := b) hμ.le hb1 hb12
    have c := T3N_2_C_le_zero hϕ hμ hr b
    have := mul_nonneg hε q1
    have := mul_le_mul_of_nonneg_left q2 hεκ
    linarith
  · subst hμ
    rw [E, if_neg (lt_irrefl 0), T3N_2_Q_zero hϕ]
    simp only [zero_mul, sub_self, mul_zero, zero_add]
    exact hεκ

lemma T3N_2_ev (C D : ℝ) (hD : 0 < D) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * C ≤ D := by
  have : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact (this.eventually (Iic_mem_nhds hD)).mono fun _ h => h

private lemma interval_ratio {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) (hp : 0 < ϕ x) :
    Tendsto (fun h : ℝ => ((x+h)*ϕ (x+h) - x*ϕ x)/(cdf ϕ (x+h)-cdf ϕ x))
      (𝓝[>] 0) (𝓝 (1 - etaReal ϕ x)) := by
  have hd : HasDerivAt (fun z => z*ϕ z) (ϕ x + x*deriv ϕ x) x := by
    simpa [Pi.mul_def] using (hasDerivAt_id' x).mul ((hϕ.1.differentiable one_ne_zero) x).hasDerivAt
  have hh := hd.tendsto_slope_zero_right.div (T3N_1_cdf_hasDerivAt hϕ x).tendsto_slope_zero_right hp.ne'
  have he : (ϕ x + x*deriv ϕ x)/ϕ x = 1-etaReal ϕ x := by unfold etaReal; field_simp; ring
  rw [← he]
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact mul_div_mul_left _ _ (inv_ne_zero hh.ne')

private lemma choose_shells {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r x y : ℝ}
    (hx : 0 ≤ x) (hxr : x < r) (hry : r ≤ y) (hpx : 0 < ϕ x) (hpy : 0 < ϕ y)
    (heta : etaReal ϕ y < etaReal ϕ x) :
    ∃ a₁ a₂ b₁ b₂ κ : ℝ, 0 ≤ a₁ ∧ a₁ < a₂ ∧ a₂ ≤ r ∧ r < b₁ ∧ b₁ < b₂ ∧ 0 < κ ∧
      κ * (cdf ϕ b₂-cdf ϕ b₁) = cdf ϕ a₂-cdf ϕ a₁ ∧
      a₂*ϕ a₂-a₁*ϕ a₁ < κ*(b₂*ϕ b₂-b₁*ϕ b₁) := by
  have hcont : ContinuousAt (etaReal ϕ) y :=
    (continuousAt_id.neg.mul (hϕ.1.continuous_deriv le_rfl).continuousAt).div hϕ.1.continuous.continuousAt hpy.ne'
  obtain ⟨b,hyb,hpb,hbη⟩ := ((hϕ.1.continuous.continuousAt.eventually (lt_mem_nhds hpy)).and
    (hcont.eventually (gt_mem_nhds heta))).exists_gt
  obtain ⟨v,hxv,hvb⟩ := exists_between (show 1-etaReal ϕ x < 1-etaReal ϕ b by linarith)
  have hmass z (hp : 0 < ϕ z) : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < cdf ϕ (z+h)-cdf ϕ z := by
    filter_upwards [(T3N_1_cdf_hasDerivAt hϕ z).tendsto_slope_zero_right.eventually (lt_mem_nhds hp),
      self_mem_nhdsWithin] with h hh (hh' : 0 < h)
    exact pos_of_mul_pos_right hh (inv_nonneg.mpr hh'.le)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < r-x := (gt_mem_nhds (sub_pos.mpr hxr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨sa,⟨⟨hA,hpa⟩,hs⟩,hsa⟩ := ((((interval_ratio hϕ x hpx).eventually (gt_mem_nhds hxv)).and
    (hmass x hpx)).and hsmall |>.and eventually_mem_nhdsWithin).exists
  obtain ⟨sb,⟨hB,hpb'⟩,hsb⟩ := (((interval_ratio hϕ b hpb).eventually (lt_mem_nhds hvb)).and
    (hmass b hpb) |>.and eventually_mem_nhdsWithin).exists
  let κ := (cdf ϕ (x+sa)-cdf ϕ x)/(cdf ϕ (b+sb)-cdf ϕ b)
  have hk : 0 < κ := div_pos hpa hpb'
  have he : κ*(cdf ϕ (b+sb)-cdf ϕ b) = cdf ϕ (x+sa)-cdf ϕ x := div_mul_cancel₀ _ hpb'.ne'
  refine ⟨x,x+sa,b,b+sb,κ,hx,lt_add_of_pos_right _ hsa,by linarith,hry.trans_lt hyb,
    lt_add_of_pos_right _ hsb,hk,he,?_⟩
  have h1 := (div_lt_iff₀ hpa).mp hA
  have h2 := (lt_div_iff₀ hpb').mp hB
  calc (x+sa)*ϕ (x+sa)-x*ϕ x < v*(cdf ϕ (x+sa)-cdf ϕ x) := h1
    _ = κ*(v*(cdf ϕ (b+sb)-cdf ϕ b)) := by rw [← he]; ring
    _ < _ := mul_lt_mul_of_pos_left h2 hk

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (r x y : ℝ) (hr : 0 < r)
    (hx : 0 ≤ x) (hxr : x < r) (hry : r ≤ y) (hpx : 0 < ϕ x) (hpy : 0 < ϕ y)
    (heta : etaReal ϕ y < etaReal ϕ x) (hder : deriv ϕ r < 0)
    (c : ℝ → ℝ) (hc : ∀ μ, c μ = 2*r*ϕ r*(μ-1) + (2*cdf ϕ r-1))
    (hw : WellPosed ϕ c) : ∃ t, IsAdmissible t ∧ 1 < inducedPrecision ϕ c t := by
  obtain ⟨a1,a2,b1,b2,κ,ha1,ha12,ha2r,hrb1,hb12,hκ,hbal,hinc⟩ :=
    choose_shells hϕ hx hxr hry hpx hpy heta
  have hb1 := (hr.trans hrb1).le
  have hb2 := hb1.trans hb12.le
  have hrb2 := (hrb1.trans hb12).le
  let k := 2*r*ϕ r
  have hk : k = 2*r*ϕ r := rfl
  let A (μ : ℝ) := a2*ϕ (μ*a2)-a1*ϕ (μ*a1)
  let B (μ : ℝ) := b2*ϕ (μ*b2)-b1*ϕ (μ*b1)
  have hsgn : A 1 < κ*B 1 := by simpa [A,B] using hinc
  have hcont : Continuous (fun μ => κ*B μ-A μ) := by have := hϕ.1.continuous; dsimp [B,A]; fun_prop
  obtain ⟨ρ',hρ',hpert⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hsgn)))
  obtain ⟨ρ, c0, hρ, hc0, hslope⟩ := T3N_2_slope hϕ hder
  obtain ⟨L, hL0, hL⟩ := T3N_2_lip hϕ (2 * (b2 + 1))
  set R := 2 * (b2 + 1) with hRdef
  set δ := min (min (1 / 2) (ρ / (2 * r))) (ρ'/2) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδρ' : δ < ρ' := lt_of_le_of_lt (min_le_right ..) (by linarith)
  have hδr2 : r * δ ≤ ρ / 2 := by
    have h1 : r * δ ≤ r * (ρ / (2 * r)) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hr.le
    have h2 : r * (ρ / (2 * r)) = ρ / 2 := by field_simp
    linarith
  have hδr : r * δ ≤ ρ := by linarith
  set β := min (min 1 (ρ / 4)) (r / 2) with hβdef
  have hβ0 : 0 < β := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hβ1 : β ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hβρ : β ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hβr : β ≤ r / 2 := min_le_right _ _
  have hwin : ∀ μ ∈ Icc (1 - δ) (1 + δ), ∀ b ∈ Icc 0 β,
      r - ρ ≤ μ * (r - b) ∧ μ * (r + b) ≤ r + ρ := by
    intro μ hμ b hb
    constructor
    · have h1 : (1 - δ) * (r - b) ≤ μ * (r - b) :=
        mul_le_mul_of_nonneg_right hμ.1 (by linarith [hb.2])
      have h2 : 0 ≤ δ * b := mul_nonneg hδ0.le hb.1
      linarith [hb.2]
    · have h1 : μ * (r + b) ≤ (1 + δ) * (r + b) :=
        mul_le_mul_of_nonneg_right hμ.2 (by linarith [hb.1])
      have h2 : δ * b ≤ (1 / 2) * (ρ / 4) := mul_le_mul hδ1 (hb.2.trans hβρ) hb.1 (by norm_num)
      linarith [hb.2]
  have hRw : ∀ μ ∈ Icc (1 - δ) (1 + δ), ∀ b ∈ Icc 0 β, ∀ a, 0 ≤ a → a ≤ b2 →
      μ * (a + b) ∈ Icc (-R) R ∧ μ * (a - b) ∈ Icc (-R) R := by
    intro μ hμ b hb a ha hab
    have hμ0 : 0 ≤ μ := by linarith [hμ.1]
    have hμ2 : μ ≤ 3 / 2 := by linarith [hμ.2]
    have hb1' : b ≤ 1 := hb.2.trans hβ1
    have m1 := mul_le_mul hμ2 (show a + b ≤ b2 + 1 by linarith) (by linarith [hb.1])
      (by norm_num : (0:ℝ) ≤ 3 / 2)
    have m2 := mul_nonneg hμ0 (show 0 ≤ a + b by linarith [hb.1])
    have m3 := mul_le_mul hμ2 hab ha (by norm_num : (0:ℝ) ≤ 3 / 2)
    have m4 := mul_nonneg hμ0 ha
    have m5 := mul_le_mul hμ2 hb1' hb.1 (by norm_num : (0:ℝ) ≤ 3 / 2)
    have m6 := mul_nonneg hμ0 hb.1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hRdef]
  obtain ⟨ε,⟨⟨⟨⟨⟨E1,E2⟩,E3⟩,E4⟩,E5⟩,hεpos⟩⟩ :=
    (((((T3N_2_ev 1 (1/2) (by norm_num)).and (T3N_2_ev κ 1 one_pos)).and
      (T3N_2_ev (L*(2+2*κ)) c0 hc0)).and
      (T3N_2_ev (1+κ) (c0*(1/4)*β^2) (by positivity))).and
      (T3N_2_ev κ (c0*r^2*δ^2) (by positivity))).and eventually_mem_nhdsWithin |>.exists
  have hεp : 0 < ε := hεpos
  have hε := hεp.le
  have hε2 : ε ≤ 1/2 := by linarith only [E1]
  have hεκ : 0 ≤ ε*κ := mul_nonneg hε hκ.le
  let t := tpert r a1 a2 b1 b2 ε κ
  have hεg : ∀ μ ∈ Icc (1 - δ) (1 + δ), ε * (1 + κ) ≤ c0 * μ ^ 2 * β ^ 2 := by
    intro μ hμ
    have h12 : 1 / 2 ≤ μ := by linarith only [hμ.1, hδ1]
    have : 1 / 4 ≤ μ ^ 2 := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ μ ^ 2 := by gcongr
    calc ε * (1 + κ) ≤ c0 * (1 / 4) * β ^ 2 := E4
      _ ≤ c0 * μ ^ 2 * β ^ 2 := by gcongr
  have htr : ∀ μ ∈ Icc (1 - δ) (1 + δ), ∀ b,
      T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ 0 := fun μ hμ b =>
    T3N_2_truthful_window hϕ hr ha1 ha12.le ha2r hb1 hb12.le hrb2 hε hε2 hκ.le
      (by linarith [hμ.1]) hc0 hslope hL hβ0 (hwin μ hμ) (hRw μ hμ) E3 (hεg μ hμ) b
  have h1w : (1:ℝ) ∈ Icc (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  have hE1 : E ϕ 1 t = T3N_2_P ϕ r a1 a2 b1 b2 ε κ 1 0 :=
    T3N_2_E_window hϕ one_pos hr.le ha1 ha12.le hb1 hb12.le (htr 1 h1w)
  let P (μ : ℝ) := T3N_2_P ϕ r a1 a2 b1 b2 ε κ μ 0
  have hP1 : P 1 = 2*cdf ϕ r - 1 := by
    dsimp only [P,T3N_2_P]
    simp only [T3N_2_Q_zero hϕ,one_mul,mul_zero,T3N_2_cdf_zero hϕ]
    linear_combination 2*ε*hbal
  have hc1 : c 1 = 2*cdf ϕ r - 1 := by simp [hc]
  change E ϕ 1 t = P 1 at hE1
  have hIR : E ϕ 1 t - c 1 = 0 := by rw [hE1,hP1,hc1,sub_self]
  have hdP (μ : ℝ) : HasDerivAt (fun μ => P μ - c μ)
      (2*r*(ϕ (μ*r)-ϕ r)+2*ε*(κ*B μ-A μ)) μ := by
    have he : (fun μ => P μ - c μ) = fun μ =>
      2*(cdf ϕ (μ*r)-cdf ϕ (μ*0))-ε*(2*(cdf ϕ (μ*a2)-cdf ϕ (μ*a1))) +
      ε*κ*(2*(cdf ϕ (μ*b2)-cdf ϕ (μ*b1))) - (k*(μ-1)+(2*cdf ϕ r-1)) := by
      funext μ; simp [P,T3N_2_P,T3N_2_Q_zero hϕ,hc,k]
    rw [he]
    apply ((((T3N_2_Q_deriv_mu hϕ μ 0 r).sub ((T3N_2_Q_deriv_mu hϕ μ a1 a2).const_mul ε)).add
      ((T3N_2_Q_deriv_mu hϕ μ b1 b2).const_mul (ε*κ))).sub
      ((((hasDerivAt_id' μ).sub_const 1).const_mul k).add_const (2*cdf ϕ r-1))).congr_deriv
    dsimp [A,B,k]; ring
  have hlow (μ : ℝ) (hμ : 0 ≤ μ) (hu : μ ≤ 1) : E ϕ μ t - c μ ≤ 0 := by
    by_cases hw' : μ ∈ Icc (1-δ) (1+δ)
    · have hμpos : 0 < μ := by linarith [hw'.1]
      rw [T3N_2_E_window hϕ hμpos hr.le ha1 ha12.le hb1 hb12.le (htr μ hw')]
      have hmon := T3N_2_le_of_deriv hu (fun ν _ => hdP ν) (by
        intro ν hν
        have hdist : dist ν 1 < ρ' := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hν.1,hν.2,hw'.1]
        have h1 := hpert hdist
        have hm := hϕ.2.2.2.2.2 (mul_nonneg (hμ.trans hν.1) hr.le) hr.le (mul_le_of_le_one_left hr.le hν.2)
        exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) (mul_nonneg (by positivity) h1.le))
      change P μ - c μ ≤ 0
      linarith [hP1,hc1]
    · have hout : μ ≤ 1-δ := by by_contra! hc'; exact hw' ⟨hc'.le,by linarith⟩
      have hgap := T3N_2_g0_gap hϕ hr hk hslope hδ0.le (by linarith) hδr hμ (Or.inl hout)
      have hupper := T3N_2_E_upper hϕ (r := r) (ε := ε) (κ := κ) hμ hr.le ha1 ha12.le hb1 hb12.le hε hεκ
      have he : T3N_2_Q ϕ 1 0 0 r = 2*cdf ϕ r-1 := by rw [T3N_2_Q_zero hϕ]; simp [T3N_2_cdf_zero hϕ]; ring
      rw [he] at hgap
      rw [hc]
      change E ϕ μ t - (k*(μ-1)+(2*cdf ϕ r-1)) ≤ 0
      change E ϕ μ t ≤ _ at hupper
      linarith
  have ht : IsAdmissible t := T3N_2_admissible hr.le hrb1 ha2r hε (by linarith) hεκ E2
  obtain ⟨m,hm⟩ := hw _ ht
  have hb : IsBestPrecision (fun μ => E ϕ μ t) c m := hm.1
  have hir : 0 ≤ E ϕ m t - c m := hIR ▸ hb.2 1 zero_le_one
  have hchoose : inducedPrecision ϕ c t = m := by
    classical
    unfold inducedPrecision precisionOf
    split
    · rename_i H
      exact (Classical.choose_spec H).1.unique hm
    · rename_i H
      exact (H ⟨m,hm,hir⟩).elim
  refine ⟨t,ht,hchoose ▸ ?_⟩
  by_contra! hmle
  have hemax := hlow m hb.1 hmle
  have hlocal : IsLocalMax (fun μ => P μ - c μ) 1 := by
    filter_upwards [Ioo_mem_nhds (show 1-δ < 1 by linarith) (show 1 < 1+δ by linarith)] with μ hμ
    have hμp : 0 < μ := by linarith [hμ.1]
    have heq := T3N_2_E_window hϕ hμp hr.le ha1 ha12.le hb1 hb12.le (htr μ ⟨hμ.1.le,hμ.2.le⟩)
    change P μ - c μ ≤ P 1 - c 1
    change E ϕ μ t = P μ at heq
    rw [← heq,hP1,hc1,sub_self]
    exact (hb.2 μ hμp.le).trans hemax
  have hz := hlocal.hasDerivAt_eq_zero (hdP 1)
  simp only [one_mul,sub_self,mul_zero,zero_add] at hz
  exact (mul_pos (mul_pos zero_lt_two hεp) (sub_pos.mpr hsgn)).ne' hz
