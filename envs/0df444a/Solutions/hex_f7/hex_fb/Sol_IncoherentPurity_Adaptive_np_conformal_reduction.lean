-- Prove2me | solution 1 for IncoherentPurity.Adaptive.np_conformal_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:22:00.820063+00:00
-- url     : https://prove2.me/submissions/f81c92ce-8703-407d-9d2d-e7933bc0e206

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

open Complex in
/-- the `n`-th root part of the inverse conformal map -/
def aux_np_s (κ : ℝ) (n : ℕ) (y : ℂ) : ℂ := κ * exp (log ((1 - y) / (1 + y)) / n)

/-- inverse of `φ`: unit disk → lens -/
def aux_np_psi (p L κ : ℝ) (n : ℕ) (y : ℂ) : ℂ := p + L * (aux_np_s κ n y / (1 + aux_np_s κ n y))

theorem aux_np_w_re (y : ℂ) (hy : ‖y‖ < 1) : 0 < ((1 - y) / (1 + y)).re := by
  have h1 : 1 + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this] at hy; simp at hy
  have hn : 0 < Complex.normSq (1 + y) := Complex.normSq_pos.mpr h1
  rw [Complex.div_re]
  have hy2 : y.re ^ 2 + y.im ^ 2 < 1 := by
    have := Complex.sq_norm y
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg y]
  have : (1 - y).re * (1 + y).re / Complex.normSq (1 + y) + (1 - y).im * (1 + y).im / Complex.normSq (1 + y)
      = (1 - y.re^2 - y.im^2) / Complex.normSq (1 + y) := by
    simp; ring
  rw [this]
  apply div_pos _ hn
  linarith

theorem aux_np_geo (p L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) (n : ℕ) (hn : 0 < n) (y : ℂ) (hy : ‖y‖ < 1) :
    0 < (aux_np_s κ n y).re ∧ ∃ x₀ : ℝ, p < x₀ ∧ x₀ < p + L ∧
      ‖aux_np_psi p L κ n y - x₀‖ < L * (Real.pi / (2 * n)) := by
  set w := (1 - y) / (1 + y) with hwdef
  have hw := aux_np_w_re y hy
  set ℓ := Complex.log w with hℓ
  set θ : ℝ := ℓ.im / n with hθdef
  set R : ℝ := Real.exp (ℓ.re / n) with hRdef
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hθ : |θ| < Real.pi / (2 * n) := by
    have h1 : |ℓ.im| < Real.pi / 2 := by
      rw [hℓ, Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    rw [hθdef, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
    calc |ℓ.im| < Real.pi / 2 := h1
      _ = Real.pi / (2 * n) * n := by field_simp
  have hθ2 : |θ| < Real.pi / 2 := by
    refine lt_of_lt_of_le hθ ?_
    rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩
  have he : Complex.exp (ℓ / n) = (R : ℂ) * Complex.exp (Complex.I * θ) := by
    rw [hRdef, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im ℓ]
    rw [hθdef]; push_cast; ring
  set ρ : ℝ := κ * R with hρdef
  have hρ : 0 < ρ := mul_pos hκ (Real.exp_pos _)
  have hs : aux_np_s κ n y = (ρ : ℂ) * Complex.exp (Complex.I * θ) := by
    simp only [aux_np_s, ← hwdef, ← hℓ, he, hρdef]; push_cast; ring
  have hsre : 0 < (aux_np_s κ n y).re := by
    rw [hs, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  refine ⟨hsre, p + L * (ρ / (1 + ρ)), ?_, ?_, ?_⟩
  · have : 0 < ρ / (1 + ρ) := by positivity
    nlinarith
  · have : ρ / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  · set s := aux_np_s κ n y
    have h1s : 1 ≤ ‖1 + s‖ := by
      have := Complex.re_le_norm (1 + s)
      simp only [Complex.add_re, Complex.one_re] at this
      linarith
    have h1s0 : (1 + s) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1s; linarith
    have h1ρ : (1 + (ρ:ℂ)) ≠ 0 := by
      have : (1 + (ρ:ℂ)) = ((1 + ρ : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (by linarith : (1 + ρ) ≠ 0)
    have hsub : ‖s - ρ‖ ≤ ρ * |θ| := by
      rw [hs, show (ρ : ℂ) * Complex.exp (Complex.I * θ) - ρ = ρ * (Complex.exp (Complex.I * θ) - 1) by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_left (by simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)) hρ.le
    have hdiff : aux_np_psi p L κ n y - ((p + L * (ρ / (1 + ρ)) : ℝ) : ℂ) =
        L * ((s - ρ) / ((1 + s) * (1 + ρ))) := by
      change (p:ℂ) + L * (s / (1 + s)) - _ = _
      push_cast
      field_simp
      ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, norm_div, norm_mul]
    have h1ρn : ‖(1 + (ρ:ℂ))‖ = 1 + ρ := by
      have : (1 + (ρ:ℂ)) = ((1 + ρ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [h1ρn]
    have hbound : ‖s - ρ‖ / (‖1 + s‖ * (1 + ρ)) ≤ |θ| := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : |θ| * (1 + ρ) ≤ |θ| * (‖1 + s‖ * (1 + ρ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      have h3 : ρ * |θ| ≤ |θ| * (1 + ρ) := by nlinarith [abs_nonneg θ]
      linarith
    calc L * (‖s - ρ‖ / (‖1 + s‖ * (1 + ρ))) ≤ L * |θ| := mul_le_mul_of_nonneg_left hbound hL.le
      _ < L * (Real.pi / (2 * n)) := mul_lt_mul_of_pos_left hθ hL

theorem aux_np_s_diff (κ : ℝ) (n : ℕ) (y : ℂ) (hy : ‖y‖ < 1) : DifferentiableAt ℂ (aux_np_s κ n) y := by
  have h1 : 1 + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this] at hy; simp at hy
  have hw : (1 - y) / (1 + y) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (aux_np_w_re y hy))
  have hd1 : DifferentiableAt ℂ (fun y : ℂ => (1 - y) / (1 + y)) y :=
    ((differentiableAt_const _).sub differentiableAt_id).div
      ((differentiableAt_const _).add differentiableAt_id) h1
  unfold aux_np_s
  exact (differentiableAt_const _).mul (((hd1.clog hw).div_const _).cexp)

theorem aux_np_psi_diff (p L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) (n : ℕ) (hn : 0 < n) (y : ℂ)
    (hy : ‖y‖ < 1) : DifferentiableAt ℂ (aux_np_psi p L κ n) y := by
  have hre := (aux_np_geo p L κ hL hκ n hn y hy).1
  have h1 : 1 + aux_np_s κ n y ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hs := aux_np_s_diff κ n y hy
  unfold aux_np_psi
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul
    (hs.div ((differentiableAt_const _).add hs) h1))

theorem aux_np_psi_inv (a b t c : ℝ) (ht : 0 < t) (hc : 0 < c) (n : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : x ∈ Set.Icc a b) :
    aux_np_psi (a - t) (b - a + 2*t) (c / (b - a + 2*t)) n
      (((1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) /
        (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) : ℝ) : ℂ) = x := by
  obtain ⟨hxa, hxb⟩ := hx
  set L := b - a + 2*t with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  set u := (x - a + t) * L / (c * (b + t - x)) with hudef
  have hu : 0 < u := by rw [hudef]; apply div_pos <;> [nlinarith; nlinarith]
  have hun : 0 < u ^ n := pow_pos hu n
  have hw : (1 - (((1 - u^n) / (1 + u^n) : ℝ) : ℂ)) / (1 + (((1 - u^n) / (1 + u^n) : ℝ) : ℂ)) =
      ((u ^ n : ℝ) : ℂ) := by
    have h1 : (1 + u^n) ≠ 0 := by linarith
    have : (1 - (1 - u^n) / (1 + u^n)) / (1 + (1 - u^n) / (1 + u^n)) = u ^ n := by
      field_simp; ring
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) this
    push_cast at h2 ⊢
    exact h2
  have hs : aux_np_s (c / L) n (((1 - u^n) / (1 + u^n) : ℝ) : ℂ) = (((x - a + t) / (b + t - x) : ℝ) : ℂ) := by
    unfold aux_np_s
    rw [hw, ← Complex.ofReal_log hun.le, Real.log_pow]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (((n * Real.log u : ℝ) : ℂ) / n) = ((Real.log u : ℝ) : ℂ) by push_cast; field_simp,
      ← Complex.ofReal_exp, Real.exp_log hu]
    rw [hudef]
    have hbx : 0 < b + t - x := by linarith
    push_cast
    field_simp
  unfold aux_np_psi
  rw [hs]
  have hbx : 0 < b + t - x := by linarith
  have hσ : 0 < (x - a + t) / (b + t - x) := div_pos (by linarith) hbx
  have : (a - t) + L * (((x - a + t) / (b + t - x)) / (1 + (x - a + t) / (b + t - x))) = x := by
    rw [hLdef]; field_simp; ring
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) this
  push_cast at h2 ⊢
  exact h2

theorem aux_np_conformal (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) (F : ℂ → ℂ)
    (hF : ∀ (z : ℂ) (x : ℝ), x ∈ Set.Icc (a - δ) (b + δ) → ‖z - x‖ < δ → DifferentiableAt ℂ F z)
    (hFf : ∀ x ∈ Set.Icc a b, F x = f x) :
    ∃ (t c : ℝ) (n : ℕ) (d : ℕ → ℝ) (r : ℝ), 0 < t ∧ 0 < c ∧
      (∀ x ∈ Set.Icc a b, ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) < 1) ∧
      (∀ x ∈ Set.Icc a b, ((1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n)) < r) ∧
      0 < n ∧ Summable (fun k => |d k| * r ^ k) ∧
      ∀ x ∈ Set.Icc a b, HasSum (fun k => d k * ((1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n)) ^ k) (f x) := by
  set t := δ / 2 with htdef
  have ht : 0 < t := by positivity
  set L := b - a + 2*t with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  set n : ℕ := ⌈L * Real.pi / δ⌉₊ + 1 with hndef
  have hn : 0 < n := Nat.succ_pos _
  have hLn : L * (Real.pi / (2 * n)) < δ := by
    have h1 : L * Real.pi / δ < n := by
      rw [hndef]; push_cast
      exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hδ] at h1
    rw [show L * (Real.pi / (2 * n)) = L * Real.pi / (2 * n) by ring, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  set c := 2 * (b - a + t) * L / t + 1 with hcdef
  have hc : 0 < c := by
    have : 0 ≤ 2 * (b - a + t) * L / t := div_nonneg (by nlinarith) ht.le
    rw [hcdef]; linarith
  set κ := c / L with hκdef
  have hκ : 0 < κ := div_pos hc hL
  set u : ℝ → ℝ := fun x => (x - a + t) * (b - a + 2*t) / (c * (b + t - x)) with hudef
  -- bounds on u
  have hu_lt : ∀ x ∈ Set.Icc a b, u x < 1 := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := hx
    simp only [hudef]
    rw [div_lt_one (by apply mul_pos hc; linarith)]
    have hct : c * t = 2 * (b - a + t) * L + t := by rw [hcdef]; field_simp
    have h1 : (x - a + t) * L ≤ (b - a + t) * L := by nlinarith
    have h2 : c * t ≤ c * (b + t - x) := by nlinarith
    rw [← hLdef]
    nlinarith
  set u₀ := t / c with hu₀def
  have hu₀ : 0 < u₀ := div_pos ht hc
  have hu_ge : ∀ x ∈ Set.Icc a b, u₀ ≤ u x := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := hx
    simp only [hudef, hu₀def]
    rw [div_le_div_iff₀ hc (by apply mul_pos hc; linarith), ← hLdef]
    have h1 : t * L ≤ (x - a + t) * L := by nlinarith
    have h2 : (b + t - x) ≤ L := by rw [hLdef]; linarith
    have h3 : t * (b + t - x) ≤ t * L := mul_le_mul_of_nonneg_left h2 ht.le
    have h4 : t * (b + t - x) ≤ (x - a + t) * L := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hc.le]
  set M := 2 / (1 + u₀ ^ n) - 1 with hMdef
  have hφ_le : ∀ x ∈ Set.Icc a b, (1 - u x ^ n) / (1 + u x ^ n) ≤ M := by
    intro x hx
    have hp : u₀ ^ n ≤ u x ^ n := pow_le_pow_left₀ hu₀.le (hu_ge x hx) n
    have h0 : 0 < u₀ ^ n := pow_pos hu₀ n
    have hux : 0 < u x := lt_of_lt_of_le hu₀ (hu_ge x hx)
    have hv : 1 + u x ^ n ≠ 0 := by positivity
    rw [hMdef, show (1 - u x ^ n) / (1 + u x ^ n) = 2 / (1 + u x ^ n) - 1 by field_simp; ring]
    have : 2 / (1 + u x ^ n) ≤ 2 / (1 + u₀ ^ n) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hφ_pos : ∀ x ∈ Set.Icc a b, 0 < (1 - u x ^ n) / (1 + u x ^ n) := by
    intro x hx
    have h0 : 0 < u x := lt_of_lt_of_le hu₀ (hu_ge x hx)
    have h1 : u x ^ n < 1 := pow_lt_one₀ h0.le (hu_lt x hx) hn.ne'
    apply div_pos <;> nlinarith [pow_pos h0 n]
  have hM1 : M < 1 := by
    rw [hMdef]
    have : 1 < 1 + u₀ ^ n := by linarith [pow_pos hu₀ n]
    have : 2 / (1 + u₀ ^ n) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hM0 : -1 < M := by
    have : 0 < 2 / (1 + u₀ ^ n) := by positivity
    rw [hMdef]; linarith
  set r := (M + 1) / 2 with hrdef
  set R := (r + 1) / 2 with hRdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hMr : M < r := by rw [hrdef]; linarith
  have hrR : r < R := by rw [hRdef]; linarith
  have hR1 : R < 1 := by rw [hRdef, hrdef]; linarith
  have hR0 : 0 < R := by linarith
  -- the holomorphic function on the disk
  set G : ℂ → ℂ := fun y => F (aux_np_psi (a - t) L κ n y) with hGdef
  have hGd : ∀ y : ℂ, ‖y‖ < 1 → DifferentiableAt ℂ G y := by
    intro y hy
    obtain ⟨_, x₀, hx₀1, hx₀2, hx₀3⟩ := aux_np_geo (a - t) L κ hL hκ n hn y hy
    have hx₀ : x₀ ∈ Set.Icc (a - δ) (b + δ) := ⟨by linarith, by rw [hLdef] at hx₀2; linarith⟩
    exact (hF _ x₀ hx₀ (lt_trans hx₀3 hLn)).comp y (aux_np_psi_diff (a - t) L κ hL hκ n hn y hy)
  set Rn : NNReal := ⟨R, hR0.le⟩
  have hGon : DifferentiableOn ℂ G (Metric.closedBall 0 Rn) := by
    intro y hy
    refine (hGd y ?_).differentiableWithinAt
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact lt_of_le_of_lt hy hR1
  have hP := hGon.hasFPowerSeriesOnBall (show (0 : NNReal) < Rn from hR0)
  set P := cauchyPowerSeries G 0 Rn
  refine ⟨t, c, n, fun k => (P.coeff k).re, r, ht, hc, hu_lt, fun x hx => lt_of_le_of_lt (hφ_le x hx) hMr,
    hn, ?_, ?_⟩
  · set rn : NNReal := ⟨r, hr0.le⟩
    have hsum := P.summable_norm_mul_pow (r := rn)
      (lt_of_lt_of_le (by exact_mod_cast hrR) hP.r_le)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
  · intro x hx
    set y : ℝ := (1 - u x ^ n) / (1 + u x ^ n) with hydef
    have hy0 := hφ_pos x hx
    have hyR : y < R := lt_of_le_of_lt (hφ_le x hx) (lt_trans hMr hrR)
    have hmem : ((y : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) Rn := by
      rw [mem_eball_zero_iff]
      have hnn : ‖((y:ℝ):ℂ)‖₊ = y.toNNReal := by
        ext
        simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
        rw [Real.coe_toNNReal _ hy0.le]
        exact abs_of_pos hy0
      rw [enorm_eq_nnnorm, hnn, ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe hy0.le]
      exact hyR
    have hs := hP.hasSum hmem
    have hG : G (0 + (y : ℂ)) = f x := by
      rw [zero_add, hGdef]
      simp only
      rw [show aux_np_psi (a - t) L κ n (y : ℂ) = x from aux_np_psi_inv a b t c ht hc n hn x hx, hFf x hx]
    rw [hG] at hs
    have hre := Complex.reCLM.hasSum hs
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    convert hre using 1
    funext k
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
    ring
/-- complexification of a real power series -/
theorem aux_np_cplx (f : ℝ → ℝ) (x : ℝ) (hf : AnalyticAt ℝ f x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (x : ℂ) ρ) ∧
      ∀ y : ℝ, |y - x| < ρ → G y = f y := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  set Pc : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => (p.coeff k : ℂ))
  have hnorm : ∀ k, ‖Pc k‖ = ‖p k‖ := by
    intro k
    rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.norm_apply_eq_norm_coef,
      Complex.norm_real]
  have hrad : (s : ℝ≥0∞) ≤ Pc.radius := by
    refine Pc.le_radius_of_summable_norm ?_
    simp only [hnorm]
    exact p.summable_norm_mul_pow (lt_of_lt_of_le hsr hp.r_le)
  have hPc : HasFPowerSeriesOnBall Pc.sum Pc 0 s :=
    (Pc.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hs0) hrad)).mono
      (by exact_mod_cast hs0) hrad
  have hG := hPc.comp_sub (x : ℂ)
  rw [zero_add] at hG
  refine ⟨s, hs0', fun z => Pc.sum (z - x), fun w hw => hG.analyticAt_of_mem ?_, fun y hy => ?_⟩
  · rw [Metric.mem_eball, edist_dist]
    rw [Metric.mem_ball] at hw
    exact (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg ENNReal.coe_ne_top).mpr (by simpa using hw)
  · have hmem : (y - x) ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
      refine lt_trans ?_ hsr
      exact (ENNReal.ofReal_lt_iff_lt_toReal (abs_nonneg _) ENNReal.coe_ne_top).mpr (by simpa using hy)
    have hsum := hp.hasSum hmem
    rw [add_sub_cancel] at hsum
    have hc := Complex.ofRealCLM.hasSum hsum
    simp only [Complex.ofRealCLM_apply] at hc
    show Pc.sum ((y : ℂ) - x) = f y
    simp only [FormalMultilinearSeries.sum]
    refine HasSum.tsum_eq ?_
    convert hc using 1
    funext k
    rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    push_cast
    simp [smul_eq_mul, mul_comm]

theorem aux_np_dist_re (z : ℂ) (x : ℝ) : |z.re - x| ≤ ‖z - x‖ := by
  have := Complex.abs_re_le_norm (z - x)
  simpa using this

/-- holomorphic extension of a function real-analytic on `[a,b]` to a uniform complex tube -/
theorem aux_np_ext (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ F : ℂ → ℂ,
      (∀ (z : ℂ) (x : ℝ), x ∈ Set.Icc (a - δ) (b + δ) → ‖z - x‖ < δ → DifferentiableAt ℂ F z) ∧
      ∀ x ∈ Set.Icc a b, F x = f x := by
  classical
  set K := Set.Icc a b with hK
  have hloc : ∀ x : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℂ → ℂ, x ∈ K →
      AnalyticOnNhd ℂ G (Metric.ball (x : ℂ) ρ) ∧ ∀ y : ℝ, |y - x| < ρ → G y = f y := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨ρ, hρ, G, h1, h2⟩ := aux_np_cplx f x (hf x hx)
      exact ⟨ρ, hρ, G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, one_pos, 0, fun h => absurd h hx⟩
  choose ρ hρ G hG using hloc
  -- compatibility on overlaps
  have hcompat : ∀ x₁ ∈ K, ∀ x₂ ∈ K, ∀ z : ℂ, z ∈ Metric.ball (x₁ : ℂ) (ρ x₁) →
      z ∈ Metric.ball (x₂ : ℂ) (ρ x₂) → G x₁ z = G x₂ z := by
    intro x₁ h₁ x₂ h₂ z hz₁ hz₂
    set U := Metric.ball (x₁ : ℂ) (ρ x₁) ∩ Metric.ball (x₂ : ℂ) (ρ x₂)
    have hUo : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hUc : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hreal : ∀ y : ℝ, (y : ℂ) ∈ U → G x₁ y = G x₂ y := by
      intro y hy
      have hy1 : |y - x₁| < ρ x₁ := by
        have := hy.1; rw [Metric.mem_ball, Complex.dist_eq] at this
        simpa [← Complex.ofReal_sub, Complex.norm_real] using this
      have hy2 : |y - x₂| < ρ x₂ := by
        have := hy.2; rw [Metric.mem_ball, Complex.dist_eq] at this
        simpa [← Complex.ofReal_sub, Complex.norm_real] using this
      rw [((hG x₁) h₁).2 y hy1, ((hG x₂) h₂).2 y hy2]
    have hz₀ : ((z.re : ℝ) : ℂ) ∈ U := by
      constructor
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [Metric.mem_ball, Complex.dist_eq] at hz₁
        exact lt_of_le_of_lt (aux_np_dist_re z x₁) hz₁
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [Metric.mem_ball, Complex.dist_eq] at hz₂
        exact lt_of_le_of_lt (aux_np_dist_re z x₂) hz₂
    have hfreq : ∃ᶠ w in nhdsWithin ((z.re : ℝ) : ℂ) {((z.re : ℝ) : ℂ)}ᶜ, G x₁ w = G x₂ w := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨V', hV'n, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV'n (hUo.mem_nhds hz₀))
      set w : ℂ := ((z.re + ε / 2 : ℝ) : ℂ)
      have hw : w ∈ Metric.ball ((z.re : ℝ) : ℂ) ε := by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [show z.re + ε / 2 - z.re = ε / 2 by ring, abs_of_pos (by positivity)]
        linarith
      refine ⟨w, hsub ⟨(hball hw).1, ?_⟩, hreal _ (hball hw).2⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, w]
      intro h
      have := Complex.ofReal_injective h
      linarith
    exact (((hG x₁) h₁).1.mono Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
      (((hG x₂) h₂).1.mono Set.inter_subset_right) hUc hz₀ hfreq ⟨hz₁, hz₂⟩
  -- the glued function
  set F : ℂ → ℂ := fun z =>
    if h : ∃ x ∈ K, z ∈ Metric.ball (x : ℂ) (ρ x) then G (Classical.choose h) z else 0 with hFdef
  have hFloc : ∀ x₁ ∈ K, ∀ z ∈ Metric.ball (x₁ : ℂ) (ρ x₁), F z = G x₁ z := by
    intro x₁ h₁ z hz
    have h : ∃ x ∈ K, z ∈ Metric.ball (x : ℂ) (ρ x) := ⟨x₁, h₁, hz⟩
    simp only [hFdef, dif_pos h]
    obtain ⟨hc1, hc2⟩ := Classical.choose_spec h
    exact hcompat _ hc1 x₁ h₁ z hc2 hz
  have hFd : ∀ x₁ ∈ K, ∀ z ∈ Metric.ball (x₁ : ℂ) (ρ x₁), DifferentiableAt ℂ F z := by
    intro x₁ h₁ z hz
    have hev : F =ᶠ[nhds z] G x₁ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) (fun w hw => hFloc x₁ h₁ w hw)
    exact (((hG x₁) h₁).1 z hz).differentiableAt.congr_of_eventuallyEq hev
  -- compactness
  obtain ⟨t, htK, hcov⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
    (fun x => Metric.ball x (ρ x / 2)) (fun x _ => Metric.ball_mem_nhds _ (half_pos (hρ x)))
  have hne : t.Nonempty := by
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.mp (hcov (Set.left_mem_Icc.mpr hab))
    exact ⟨x, hx⟩
  obtain ⟨xm, hxm, hmin⟩ := t.exists_min_image ρ hne
  refine ⟨ρ xm / 4, by linarith [hρ xm], F, fun z x hx hzx => ?_, fun x hx => ?_⟩
  · set x' := max a (min x b)
    have hx'K : x' ∈ K := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hρm := hρ xm
    have hxx' : |x - x'| ≤ ρ xm / 4 := by
      obtain ⟨h1, h2⟩ := hx
      rw [abs_le]; constructor
      · simp only [x']
        rcases le_total x b with h | h
        · rw [min_eq_left h]; rcases le_total a x with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · rw [min_eq_right h, max_eq_right hab]; linarith
      · simp only [x']
        rcases le_total x b with h | h
        · rw [min_eq_left h]; rcases le_total a x with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · rw [min_eq_right h, max_eq_right hab]; linarith
    obtain ⟨xj, hxj, hx'j⟩ := Set.mem_iUnion₂.mp (hcov hx'K)
    have hρj := hmin xj hxj
    rw [Metric.mem_ball, Real.dist_eq] at hx'j
    refine hFd xj (htK xj hxj) z ?_
    rw [Metric.mem_ball, Complex.dist_eq]
    have e1 : z - xj = (z - x) + (((x - x' : ℝ) : ℂ)) + (((x' - xj : ℝ) : ℂ)) := by push_cast; ring
    rw [e1]
    calc ‖(z - x) + (((x - x' : ℝ) : ℂ)) + (((x' - xj : ℝ) : ℂ))‖
        ≤ ‖z - x‖ + ‖(((x - x' : ℝ) : ℂ))‖ + ‖(((x' - xj : ℝ) : ℂ))‖ := norm_add₃_le
      _ = ‖z - x‖ + |x - x'| + |x' - xj| := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ρ xj := by linarith
  · have hxin : (x : ℂ) ∈ Metric.ball (x : ℂ) (ρ x) := Metric.mem_ball_self (hρ x)
    have h : ∃ x₁ ∈ K, (x : ℂ) ∈ Metric.ball (x₁ : ℂ) (ρ x₁) := ⟨x, hx, hxin⟩
    simp only [hFdef, dif_pos h]
    obtain ⟨hc1, hc2⟩ := Classical.choose_spec h
    refine ((hG _) hc1).2 x ?_
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hc2
    exact hc2

theorem solution (a b : ℝ) (f : ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x) :
    ∃ (t c : ℝ) (n : ℕ) (d : ℕ → ℝ) (r : ℝ), 0 < t ∧ 0 < c ∧
      (∀ x ∈ Set.Icc a b, ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) < 1) ∧
      (∀ x ∈ Set.Icc a b, ((1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n)) < r) ∧
      0 < n ∧ Summable (fun k => |d k| * r ^ k) ∧
      ∀ x ∈ Set.Icc a b, HasSum (fun k => d k * ((1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n)) ^ k) (f x) := by
  obtain ⟨δ, hδ, F, hF, hFf⟩ := aux_np_ext a b f hab hf
  exact aux_np_conformal a b f hab δ hδ F hF hFf
