-- Prove2me | solution 1 for TaoToy.coefficient_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T02:09:20.563486+00:00
-- url     : https://prove2.me/submissions/83846cd1-aa88-458a-85e8-f7b8915a8d68

import Mathlib

namespace TaoToy

open Complex Filter Topology intervalIntegral

/-- `e_ω(t) = exp(i ω t)`. -/
noncomputable def E (ω t : ℝ) : ℂ := Complex.exp (((ω * t : ℝ) : ℂ) * I)

lemma continuous_E (ω : ℝ) : Continuous (E ω) := by
  unfold E; fun_prop

lemma norm_E (ω t : ℝ) : ‖E ω t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- `|∫_a^b e^{iωt} dt| ≤ 2/|ω|` for `ω ≠ 0`. -/
lemma norm_integral_E_le (ω a b : ℝ) (hω : ω ≠ 0) : ‖∫ t in a..b, E ω t‖ ≤ 2 / |ω| := by
  have hc : ((ω : ℂ) * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hω) I_ne_zero
  have hEq : (fun t : ℝ => E ω t) = fun t : ℝ => Complex.exp (((ω : ℂ) * I) * t) := by
    funext t; unfold E; congr 1; push_cast; ring
  rw [hEq, integral_exp_mul_complex hc]
  have h1 : ∀ s : ℝ, ‖Complex.exp (((ω : ℂ) * I) * s)‖ = 1 := fun s => by
    have := norm_E ω s; unfold E at this
    rwa [show (((ω * s : ℝ) : ℂ) * I) = ((ω : ℂ) * I) * s by push_cast; ring] at this
  have hn : ‖(ω : ℂ) * I‖ = |ω| := by simp
  rw [norm_div, hn, div_le_div_iff_of_pos_right (abs_pos.2 hω)]
  calc ‖Complex.exp (↑ω * I * ↑b) - Complex.exp (↑ω * I * ↑a)‖
      ≤ ‖Complex.exp (↑ω * I * ↑b)‖ + ‖Complex.exp (↑ω * I * ↑a)‖ := norm_sub_le _ _
    _ = 2 := by rw [h1, h1]; norm_num

lemma integral_E_zero (a b : ℝ) : ∫ t in a..b, E 0 t = (b - a : ℝ) := by
  simp [E]

variable {N : ℕ} (c : Fin N → ℂ) (ξ : Fin N → ℝ)

/-- The trigonometric polynomial `f(t) = Σ_j c_j e^{i ξ_j t}`. -/
noncomputable def f (t : ℝ) : ℂ := ∑ j, c j * Complex.exp (ξ j * t * I)

lemma f_eq (t : ℝ) : f c ξ t = ∑ j, c j * E (ξ j) t := by
  unfold f E; congr 1; ext j; push_cast; ring_nf

lemma continuous_f : Continuous (f c ξ) := by
  unfold f; fun_prop

/-- Pointwise expansion: `Re f(t) · e^{-iηt} = Σ_k (c_k/2) e^{i(ξ_k-η)t} + (conj c_k/2) e^{-i(ξ_k+η)t}`. -/
lemma re_f_mul_E (η t : ℝ) :
    (((f c ξ t).re : ℝ) : ℂ) * E (-η) t =
      ∑ k, (c k / 2 * E (ξ k - η) t + (starRingEnd ℂ) (c k) / 2 * E (-(ξ k + η)) t) := by
  rw [Complex.re_eq_add_conj, f_eq, map_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : E (ξ k - η) t = E (ξ k) t * E (-η) t := by
    unfold E; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : E (-(ξ k + η)) t = (starRingEnd ℂ) (E (ξ k) t) * E (-η) t := by
    unfold E; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [e1, e2, map_mul]; ring

/-- Integrated expansion over any interval. -/
lemma integral_re_f_mul_E (η a b : ℝ) :
    ∫ t in a..b, (((f c ξ t).re : ℝ) : ℂ) * E (-η) t =
      ∑ k, (c k / 2 * ∫ t in a..b, E (ξ k - η) t) +
        ∑ k, ((starRingEnd ℂ) (c k) / 2 * ∫ t in a..b, E (-(ξ k + η)) t) := by
  simp_rw [re_f_mul_E]
  have hc1 : ∀ k, Continuous fun t => c k / 2 * E (ξ k - η) t := fun k =>
    continuous_const.mul (continuous_E _)
  have hc2 : ∀ k, Continuous fun t => (starRingEnd ℂ) (c k) / 2 * E (-(ξ k + η)) t := fun k =>
    continuous_const.mul (continuous_E _)
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun t => c k / 2 * E (ξ k - η) t + (starRingEnd ℂ) (c k) / 2 * E (-(ξ k + η)) t)
      MeasureTheory.volume a b := fun k _ => ((hc1 k).add (hc2 k)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_add ((hc1 k).intervalIntegrable _ _) ((hc2 k).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]


lemma norm_sum_mul_le {ι : Type*} (s : Finset ι) (a J : ι → ℂ) (B : ι → ℝ)
    (h : ∀ k ∈ s, ‖J k‖ ≤ B k) : ‖∑ k ∈ s, a k * J k‖ ≤ ∑ k ∈ s, ‖a k‖ * B k := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg _)

/-- Constant bounding `|∫ Re f|` over every window. -/
noncomputable def K0 : ℝ := ∑ k, ‖c k / 2‖ * (2 / |ξ k|) + ∑ k, ‖(starRingEnd ℂ) (c k) / 2‖ * (2 / |ξ k|)

/-- Constant bounding the error in extracting `c_j`. -/
noncomputable def Kj (j : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, ‖c k / 2‖ * (2 / |ξ k - ξ j|) +
    ∑ k, ‖(starRingEnd ℂ) (c k) / 2‖ * (2 / |-(ξ k + ξ j)|)

variable {c ξ}

lemma E_neg_zero (t : ℝ) : E (-0) t = 1 := by simp [E]

/-- `|∫_a^b Re f| ≤ K0` when all frequencies are nonzero. -/
lemma abs_integral_re_le (hpos : ∀ k, 0 < ξ k) (a b : ℝ) :
    |∫ t in a..b, (f c ξ t).re| ≤ K0 c ξ := by
  have h := integral_re_f_mul_E c ξ 0 a b
  simp only [E_neg_zero, mul_one, sub_zero, add_zero] at h
  rw [intervalIntegral.integral_ofReal] at h
  calc |∫ t in a..b, (f c ξ t).re| = ‖((∫ t in a..b, (f c ξ t).re : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = _ := by rw [h]
    _ ≤ K0 c ξ := by
      unfold K0
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact norm_sum_mul_le _ _ _ _ fun k _ => norm_integral_E_le _ _ _ (hpos k).ne'
      · refine norm_sum_mul_le _ _ _ _ fun k _ => ?_
        have := norm_integral_E_le (-(ξ k)) a b (neg_ne_zero.2 (hpos k).ne')
        simpa [abs_neg] using this

/-- Extraction of `c_j`: `‖I(ξ_j) - (c_j/2)(b-a)‖ ≤ Kj`. -/
lemma extract_le (hinj : Function.Injective ξ) (hpos : ∀ k, 0 < ξ k) (j : Fin N) (a b : ℝ) :
    ‖(∫ t in a..b, (((f c ξ t).re : ℝ) : ℂ) * E (-(ξ j)) t) - c j / 2 * ((b - a : ℝ) : ℂ)‖
      ≤ Kj c ξ j := by
  rw [integral_re_f_mul_E, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self,
    integral_E_zero]
  have : c j / 2 * ((b - a : ℝ) : ℂ) + (∑ k ∈ Finset.univ.erase j,
        c k / 2 * ∫ t in a..b, E (ξ k - ξ j) t) +
      (∑ k, (starRingEnd ℂ) (c k) / 2 * ∫ t in a..b, E (-(ξ k + ξ j)) t) - c j / 2 * ((b - a : ℝ) : ℂ)
      = (∑ k ∈ Finset.univ.erase j, c k / 2 * ∫ t in a..b, E (ξ k - ξ j) t) +
      ∑ k, (starRingEnd ℂ) (c k) / 2 * ∫ t in a..b, E (-(ξ k + ξ j)) t := by ring
  rw [this]
  unfold Kj
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_sum_mul_le _ _ _ _ fun k hk => norm_integral_E_le _ _ _ ?_
    exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hk) (hinj h)
  · refine norm_sum_mul_le _ _ _ _ fun k _ => norm_integral_E_le _ _ _ ?_
    exact neg_ne_zero.2 (add_pos (hpos k) (hpos j)).ne'

/-- One window: `‖c_j‖/2 · l ≤ 2A l + K0 + Kj`. -/
lemma window_bound (hinj : Function.Injective ξ) (hpos : ∀ k, 0 < ξ k) (A : ℝ) (hA0 : 0 ≤ A)
    (j : Fin N) (y l : ℝ) (hl : 0 ≤ l) (hA : ∀ t ∈ Set.Icc y (y + l), (f c ξ t).re ≤ A) :
    ‖c j‖ / 2 * l ≤ 2 * A * l + K0 c ξ + Kj c ξ j := by
  have hyl : y ≤ y + l := by linarith
  have hg : Continuous fun t => (f c ξ t).re := Complex.continuous_re.comp (continuous_f c ξ)
  -- `‖I(ξ_j)‖ ≤ ∫ |g| ≤ ∫ (2A - g) = 2Al - ∫ g ≤ 2Al + K0`
  have hI : ‖∫ t in y..y + l, (((f c ξ t).re : ℝ) : ℂ) * E (-(ξ j)) t‖ ≤ 2 * A * l + K0 c ξ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hyl).trans ?_
    have hpt : ∀ t ∈ Set.Icc y (y + l), ‖(((f c ξ t).re : ℝ) : ℂ) * E (-(ξ j)) t‖ ≤
        2 * A - (f c ξ t).re := by
      intro t ht
      rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := hA t ht
      rw [abs_le']; constructor <;> linarith
    have hc1 : Continuous fun t => ‖(((f c ξ t).re : ℝ) : ℂ) * E (-(ξ j)) t‖ :=
      ((Complex.continuous_ofReal.comp hg).mul (continuous_E _)).norm
    refine (intervalIntegral.integral_mono_on hyl (hc1.intervalIntegrable _ _)
      ((continuous_const.sub hg).intervalIntegrable _ _) hpt).trans ?_
    have hs := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := y) (b := y + l)
      (f := fun _ => 2 * A) (g := fun t => (f c ξ t).re) intervalIntegrable_const
      (hg.intervalIntegrable _ _)
    simp only [Pi.sub_apply]
    rw [hs, intervalIntegral.integral_const, smul_eq_mul]
    have := abs_integral_re_le hpos y (y + l) (c := c)
    rw [abs_le] at this
    linarith
  have hE := extract_le hinj hpos j y (y + l) (c := c)
  have hnorm : ‖c j / 2 * (((y + l) - y : ℝ) : ℂ)‖ = ‖c j‖ / 2 * l := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, show (y + l) - y = l by ring,
      abs_of_nonneg hl]
    norm_num
  have := norm_sub_le_norm_sub_add_norm_sub (c j / 2 * (((y + l) - y : ℝ) : ℂ))
    (∫ t in y..y + l, (((f c ξ t).re : ℝ) : ℂ) * E (-(ξ j)) t) 0
  rw [sub_zero, sub_zero, hnorm, norm_sub_rev] at this
  linarith

/-- `A ≥ 0` is forced by windows of unbounded length (the mean of `Re f` tends to `0`). -/
lemma A_nonneg (hpos : ∀ k, 0 < ξ k) (A : ℝ) (y l : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (hA : ∀ n, ∀ t ∈ Set.Icc (y n) (y n + l n), (f c ξ t).re ≤ A) : 0 ≤ A := by
  by_contra hneg
  push Not at hneg
  obtain ⟨n, hn⟩ := (hl.eventually_gt_atTop (K0 c ξ / (-A) + 0)).exists
  have hK : 0 ≤ K0 c ξ := (abs_nonneg _).trans (abs_integral_re_le hpos 0 0 (c := c))
  have hln : 0 ≤ l n := by
    have : 0 ≤ K0 c ξ / (-A) := div_nonneg hK (by linarith)
    linarith
  have hyl : y n ≤ y n + l n := by linarith
  have hg : Continuous fun t => (f c ξ t).re := Complex.continuous_re.comp (continuous_f c ξ)
  have h1 : ∫ t in y n..y n + l n, (f c ξ t).re ≤ A * l n := by
    have := intervalIntegral.integral_mono_on hyl (hg.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := A)) (hA n)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith [show y n + l n - y n = l n by ring]
  have h2 := abs_integral_re_le hpos (y n) (y n + l n) (c := c)
  rw [abs_le] at h2
  have h3 : K0 c ξ < -A * l n := by
    rw [add_zero, div_lt_iff₀ (by linarith)] at hn; linarith
  linarith

/-- **Tao's toy proposition** (Zulip, GRH Polymath, 2026): let `f(t) = Σ_j c_j e^{i ξ_j t}` with
distinct, strictly positive frequencies. If `Re f ≤ A` on windows `[y_n, y_n + l_n]` with
`l_n → ∞`, then `|c_j| ≤ 4A` for every `j`. -/
theorem tao_toy (N : ℕ) (c : Fin N → ℂ) (ξ : Fin N → ℝ) (hinj : Function.Injective ξ)
    (hpos : ∀ j, 0 < ξ j) (A : ℝ) (y l : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (hA : ∀ n, ∀ t ∈ Set.Icc (y n) (y n + l n),
      (∑ j, c j * Complex.exp (ξ j * t * Complex.I)).re ≤ A) :
    ∀ j, ‖c j‖ ≤ 4 * A := by
  intro j
  have hA' : ∀ n, ∀ t ∈ Set.Icc (y n) (y n + l n), (f c ξ t).re ≤ A := hA
  have hA0 := A_nonneg hpos A y l hl hA'
  by_contra hgt
  push Not at hgt
  have hd : 0 < ‖c j‖ / 2 - 2 * A := by linarith
  have hK : 0 ≤ K0 c ξ + Kj c ξ j := by
    have h1 : 0 ≤ K0 c ξ := (abs_nonneg _).trans (abs_integral_re_le hpos 0 0 (c := c))
    have h2 : 0 ≤ Kj c ξ j := (norm_nonneg _).trans (extract_le hinj hpos j 0 0 (c := c))
    linarith
  obtain ⟨n, hn⟩ := (hl.eventually_gt_atTop ((K0 c ξ + Kj c ξ j) / (‖c j‖ / 2 - 2 * A))).exists
  have hln : 0 ≤ l n := (div_nonneg hK hd.le).trans hn.le
  have hw := window_bound hinj hpos A hA0 j (y n) (l n) hln (hA' n)
  rw [div_lt_iff₀ hd] at hn
  nlinarith

/-- The positivity hypothesis cannot be dropped (Tao): with a zero frequency, `f ≡ -5` has
`Re f ≤ 0` everywhere but `|c| = 5 > 4 · 0`. -/
theorem zero_mode_counterexample :
    ¬ ∀ (N : ℕ) (c : Fin N → ℂ) (ξ : Fin N → ℝ), Function.Injective ξ → ∀ (A : ℝ) (y l : ℕ → ℝ),
      Tendsto l atTop atTop →
      (∀ n, ∀ t ∈ Set.Icc (y n) (y n + l n),
        (∑ j, c j * Complex.exp (ξ j * t * Complex.I)).re ≤ A) →
      ∀ j, ‖c j‖ ≤ 4 * A := by
  intro h
  have := h 1 (fun _ => -5) (fun _ => 0) (fun a b _ => Subsingleton.elim a b) 0 (fun _ => 0)
    (fun n => n) tendsto_natCast_atTop_atTop (by intro n t _; simp) 0
  norm_num at this

end TaoToy

theorem solution (N : ℕ) (c : Fin N → ℂ) (ξ : Fin N → ℝ) (hinj : Function.Injective ξ)
    (hpos : ∀ j, 0 < ξ j) (A : ℝ) (y l : ℕ → ℝ) (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hA : ∀ n, ∀ t ∈ Set.Icc (y n) (y n + l n),
      (∑ j, c j * Complex.exp (ξ j * t * Complex.I)).re ≤ A) :
    ∀ j, ‖c j‖ ≤ 4 * A :=
  TaoToy.tao_toy N c ξ hinj hpos A y l hl hA
