-- Prove2me | solution 1 for Young.Hybrid.contour_shift
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:34:06.228745+00:00
-- url     : https://prove2.me/submissions/aca7b1cc-d0f2-44b8-a651-5c1f4d11afb4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Theorems.hex_34.hex_fd.Thm_Young_Hybrid_tendsto_integral_inv_line
import Mathlib

/-!
# Shifting a vertical contour past a simple pole (blueprint, stage 6)

`contour_shift`: let `a < Re s₀ < b`, and let `f = G + c/(s - s₀)` off `s₀`, where `G` is
holomorphic on the closed strip `a ≤ Re s ≤ b`. If `f` is integrable on the lines `Re s = a` and
`Re s = b` and `f(σ + iT) → 0` as `|T| → ∞` uniformly in `σ ∈ [a, b]`, then
`∫ f(b + it) dt - ∫ f(a + it) dt = 2π c`, that is
`(1/2πi) ∫_{(b)} f - (1/2πi) ∫_{(a)} f = c = Res_{s₀} f`.

The proof applies Cauchy's theorem for rectangles (Mathlib) to `G` on `[a, b] × [-T, T]` and lets
`T → ∞`. The polar part is integrated by hand:
`∫_l^r du/(β + iu) = arctan(r/β) - arctan(l/β) - (i/2)(log(β² + r²) - log(β² + l²))`
(`integral_inv_line`), which tends to `π sign β` on `[-T - y₀, T - y₀]` (`tendsto_integral_inv_line`).
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid







/-- On a path avoiding `s₀`, `∫ f(γ) = ∫ G(γ) + c ∫ 1/(γ - s₀)` when `f = G + c/(s - s₀)`. -/
theorem integral_path_split {f G : ℂ → ℂ} {s₀ c : ℂ} (hfG : ∀ s, s ≠ s₀ → f s = G s + c / (s - s₀))
    {γ : ℝ → ℂ} (hγ : Continuous γ) {l r : ℝ} (hGc : ContinuousOn (G ∘ γ) (uIcc l r))
    (hne : ∀ t ∈ uIcc l r, γ t ≠ s₀) :
    ∫ t in l..r, f (γ t) = (∫ t in l..r, G (γ t)) + c * ∫ t in l..r, 1 / (γ t - s₀) := by
  have hPc : ContinuousOn (fun t ↦ 1 / (γ t - s₀)) (uIcc l r) :=
    continuousOn_const.div (hγ.sub continuous_const).continuousOn
      fun t ht ↦ sub_ne_zero.2 (hne t ht)
  have h1 : IntervalIntegrable (fun t ↦ G (γ t)) volume l r := hGc.intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ c * (1 / (γ t - s₀))) volume l r :=
    hPc.intervalIntegrable.const_mul c
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simp only [hfG (γ t) (hne t ht), mul_one_div]

theorem tendsto_integral_horizontal {f : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc a b,
      ‖f (σ + T * I)‖ ≤ ε ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε) :
    Tendsto (fun T : ℝ ↦ ∫ x in a..b, f (x + T * I)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ ∫ x in a..b, f (x + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  have hba : 0 < b - a := by linarith
  have hx' : ∀ x ∈ uIoc a b, x ∈ Icc a b := fun x hx ↦ by
    rw [uIoc_of_le hab.le] at hx; exact ⟨hx.1.le, hx.2⟩
  have hfin : ∀ ε > 0, ε / (2 * (b - a)) * |b - a| < ε := fun ε hε ↦ by
    rw [abs_of_pos hba]
    calc ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
      _ < ε := by linarith
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := hdec (ε / (2 * (b - a))) (by positivity)
    refine ⟨T₀, fun T hT ↦ ?_⟩
    rw [dist_zero_right]
    exact lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
      fun x hx ↦ (hT₀ T hT x (hx' x hx)).1) (hfin ε hε)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := hdec (ε / (2 * (b - a))) (by positivity)
    refine ⟨T₀, fun T hT ↦ ?_⟩
    rw [dist_zero_right]
    exact lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
      fun x hx ↦ (hT₀ T hT x (hx' x hx)).2) (hfin ε hε)

theorem tendsto_integral_horizontal_pole {a b : ℝ} (s₀ : ℂ) :
    Tendsto (fun T : ℝ ↦ ∫ x in a..b, 1 / ((x : ℂ) + T * I - s₀)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ ∫ x in a..b, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - s₀)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ |b - a| / (T - |s₀.im|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have key : ∀ τ : ℝ, |s₀.im| < |τ| → ∀ x : ℝ,
      ‖1 / ((x : ℂ) + τ * I - s₀)‖ ≤ 1 / (|τ| - |s₀.im|) := by
    intro τ hτ x
    have hpos : 0 < |τ| - |s₀.im| := by linarith
    have him : |τ| - |s₀.im| ≤ ‖(x : ℂ) + τ * I - s₀‖ := by
      have h1 : ((x : ℂ) + τ * I - s₀).im = τ - s₀.im := by simp
      calc |τ| - |s₀.im| ≤ |τ - s₀.im| := abs_sub_abs_le_abs_sub _ _
        _ = |((x : ℂ) + τ * I - s₀).im| := by rw [h1]
        _ ≤ ‖(x : ℂ) + τ * I - s₀‖ := Complex.abs_im_le_norm _
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hpos him
  constructor
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (|s₀.im|)] with T hT
    have hT' : |s₀.im| < |T| := lt_of_lt_of_le hT (le_abs_self T)
    have hTT : |T| = T := abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hT)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ key T hT' x).trans ?_
    rw [hTT]
    exact le_of_eq (by ring)
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (|s₀.im|)] with T hT
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg _) hT
    have hT' : |s₀.im| < |(-T)| := by rw [abs_neg, abs_of_pos hT0]; exact hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ key (-T) hT' x).trans ?_
    rw [abs_neg, abs_of_pos hT0]
    exact le_of_eq (by ring)



end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

/-- **Contour shift past a simple pole**: `∫ f(b + it) dt - ∫ f(a + it) dt = 2π c`. -/
theorem solution {f G : ℂ → ℂ} {a b : ℝ} {s₀ c : ℂ} (ha : a < s₀.re) (hb : s₀.re < b)
    (hG : DifferentiableOn ℂ G (Icc a b ×ℂ univ))
    (hfG : ∀ s, s ≠ s₀ → f s = G s + c / (s - s₀))
    (hfa : Integrable fun t : ℝ ↦ f (a + t * I)) (hfb : Integrable fun t : ℝ ↦ f (b + t * I))
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc a b,
      ‖f (σ + T * I)‖ ≤ ε ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε) :
    (∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I) = 2 * Real.pi * c := by
  have hab : a < b := ha.trans hb
  have hGc : ContinuousOn G (Icc a b ×ℂ univ) := hG.continuousOn
  -- the four paths
  have hmem : ∀ x : ℝ, ∀ y : ℝ, x ∈ Icc a b → (x : ℂ) + y * I ∈ Icc a b ×ℂ univ := by
    intro x y hx
    simp [Complex.mem_reProdIm, hx]
  have hpathc : ∀ y : ℝ, Continuous fun x : ℝ ↦ (x : ℂ) + y * I := fun y ↦ by fun_prop
  have hpathv : ∀ x : ℝ, Continuous fun y : ℝ ↦ (x : ℂ) + y * I := fun x ↦ by fun_prop
  have hGh : ∀ y : ℝ, ContinuousOn (G ∘ fun x : ℝ ↦ (x : ℂ) + y * I) (uIcc a b) := fun y ↦
    hGc.comp (hpathc y).continuousOn fun x hx ↦ hmem x y (by rwa [uIcc_of_le hab.le] at hx)
  have hGv : ∀ x ∈ Icc a b, ∀ T : ℝ, ContinuousOn (G ∘ fun y : ℝ ↦ (x : ℂ) + y * I) (uIcc (-T) T) :=
    fun x hx T ↦ hGc.comp (hpathv x).continuousOn fun y _ ↦ hmem x y hx
  have hneh : ∀ y : ℝ, y ≠ s₀.im → ∀ x : ℝ, (x : ℂ) + y * I ≠ s₀ := fun y hy x h ↦
    hy (by rw [← h]; simp)
  have hnev : ∀ x : ℝ, x ≠ s₀.re → ∀ y : ℝ, (x : ℂ) + y * I ≠ s₀ := fun x hx y h ↦
    hx (by rw [← h]; simp)
  -- Cauchy's theorem on `[a, b] × [-T, T]`, rewritten in terms of `f`
  set J : ℝ → ℂ := fun T ↦ (∫ y in -T..T, f (b + y * I)) - ∫ y in -T..T, f (a + y * I)
  set Pv : ℝ → ℂ := fun T ↦ (∫ y in -T..T, 1 / ((b : ℂ) + y * I - s₀)) -
    ∫ y in -T..T, 1 / ((a : ℂ) + y * I - s₀)
  set Hf : ℝ → ℂ := fun T ↦ (∫ x in a..b, f (x + ((-T : ℝ) : ℂ) * I)) - ∫ x in a..b, f (x + T * I)
  set Hp : ℝ → ℂ := fun T ↦ (∫ x in a..b, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - s₀)) -
    ∫ x in a..b, 1 / ((x : ℂ) + T * I - s₀)
  have hid : ∀ T : ℝ, |s₀.im| < T → I * J T = -Hf T + c * Hp T + I * (c * Pv T) := by
    intro T hT
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg _) hT
    have hy1 : (T : ℝ) ≠ s₀.im := fun h ↦ by
      have := le_abs_self s₀.im; linarith
    have hy2 : (-T : ℝ) ≠ s₀.im := fun h ↦ by
      have := neg_abs_le s₀.im; linarith
    have hC := integral_boundary_rect_eq_zero_of_differentiableOn G ⟨a, -T⟩ ⟨b, T⟩
      (hG.mono fun z hz ↦ by
        rw [Complex.mem_reProdIm] at hz ⊢
        refine ⟨?_, trivial⟩
        simpa [uIcc_of_le hab.le] using hz.1)
    simp only [smul_eq_mul] at hC
    have e1 := integral_path_split hfG (hpathc (-T)) (hGh (-T)) fun x _ ↦ hneh _ hy2 x
    have e2 := integral_path_split hfG (hpathc T) (hGh T) fun x _ ↦ hneh _ hy1 x
    have e3 := integral_path_split hfG (hpathv b) (hGv b ⟨hab.le, le_rfl⟩ T) fun y _ ↦ hnev _ hb.ne' y
    have e4 := integral_path_split hfG (hpathv a) (hGv a ⟨le_rfl, hab.le⟩ T) fun y _ ↦ hnev _ ha.ne y
    simp only [J, Hf, Hp, Pv]
    rw [e1, e2, e3, e4]
    linear_combination hC
  -- the limits
  have hJ : Tendsto J atTop (𝓝 ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I))) :=
    (intervalIntegral_tendsto_integral hfb tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hfa tendsto_neg_atTop_atBot tendsto_id)
  have hHf : Tendsto Hf atTop (𝓝 0) := by
    have h := tendsto_integral_horizontal hab hdec
    have h' := h.2.sub h.1
    rw [sub_zero] at h'
    exact h'
  have hHp : Tendsto Hp atTop (𝓝 0) := by
    have h := tendsto_integral_horizontal_pole (a := a) (b := b) s₀
    have h' := h.2.sub h.1
    rw [sub_zero] at h'
    exact h'
  have hline : ∀ x : ℝ, x ≠ s₀.re → Tendsto (fun T : ℝ ↦ ∫ y in -T..T, 1 / ((x : ℂ) + y * I - s₀))
      atTop (𝓝 (((if 0 < x - s₀.re then Real.pi else -Real.pi : ℝ)) : ℂ)) := by
    intro x hx
    have := tendsto_integral_inv_line (sub_ne_zero.2 hx) s₀.im
    refine this.congr fun T ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1
    apply Complex.ext <;> simp
  have hPv : Tendsto Pv atTop (𝓝 ((Real.pi : ℂ) - (-Real.pi : ℝ))) := by
    have h1 := hline b hb.ne'
    have h2 := hline a ha.ne
    rw [if_pos (by linarith)] at h1
    rw [if_neg (by linarith)] at h2
    exact h1.sub h2
  have hR := ((hHf.neg.add (hHp.const_mul c)).add ((hPv.const_mul c).const_mul I))
  have hL := hJ.const_mul I
  have hev : (fun T ↦ I * J T) =ᶠ[atTop] fun T ↦ -Hf T + c * Hp T + I * (c * Pv T) := by
    filter_upwards [eventually_gt_atTop (|s₀.im|)] with T hT using hid T hT
  have huniq := tendsto_nhds_unique (hL.congr' hev) hR
  have hI : I ≠ 0 := I_ne_zero
  have : I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)) = I * (2 * Real.pi * c) := by
    rw [huniq]
    push_cast
    ring
  exact mul_left_cancel₀ hI this
