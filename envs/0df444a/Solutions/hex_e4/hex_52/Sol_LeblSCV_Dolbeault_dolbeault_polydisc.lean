-- Prove2me | solution 1 for LeblSCV.Dolbeault.dolbeault_polydisc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:57:43.636705+00:00
-- url     : https://prove2.me/submissions/d04f133f-01e0-4d1d-8dd6-8d400351ae58

import Mathlib
import Definitions.hex_36.hex_76.Def_LeblSCV_Shared_wirtingerBar
import Definitions.hex_9d.hex_7e.Def_LeblSCV_Shared_polydisc
import Definitions.hex_aa.hex_67.Def_LeblSCV_Dolbeault_DolbeaultVanishes
import Definitions.hex_f5.hex_dd.Def_LeblSCV_Dolbeault_IsPossiblyUnboundedPolydisc
import Theorems.hex_24.hex_68.Thm_LeblSCV_Dolbeault_dolbeault_grothendieck
import Theorems.hex_65.hex_b2.Thm_LeblSCV_Holomorphic_power_series_on_polydisc
import Theorems.hex_b2.hex_e4.Thm_LeblSCV_Holomorphic_holomorphic_contDiff_and_wirtinger_holomorphic


section Part0

set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open Complex (I)

namespace DbarKey

/-- one-variable `∂/∂z̄` via the real Fréchet derivative -/
noncomputable def dbar1 (φ : ℂ → ℂ) (x : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x 1 + I * fderiv ℝ φ x I)

/-- the unit vector `e^{iθ}` -/
noncomputable def u (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I

theorem continuous_u : Continuous u := by unfold u; fun_prop

theorem polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = (p.1 : ℂ) * u p.2 := by
  simp [Complex.polarCoord_symm_apply, u]

theorem norm_mul_u (r θ : ℝ) : ‖(r : ℂ) * u θ‖ = |r| := by
  rw [← polar_eq (r, θ)]
  exact Complex.norm_polarCoord_symm (r, θ)

theorem hasDerivAt_u (θ : ℝ) : HasDerivAt u (I * u θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const I
  have := h1.add h2
  have h3 : I * u θ = ((-Real.sin θ : ℝ) : ℂ) + ((Real.cos θ : ℝ) : ℂ) * I := by
    rw [show u θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I from rfl]
    simp only [Complex.ofReal_neg]
    linear_combination ((Real.sin θ : ℂ)) * Complex.I_sq
  rw [h3]
  exact this

theorem lin (L : ℂ →L[ℝ] ℂ) (x : ℂ) : L x = (x.re : ℂ) * L 1 + (x.im : ℂ) * L I := by
  have hx : x = x.re • (1 : ℂ) + x.im • I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem pointwise (L : ℂ →L[ℝ] ℂ) (r θ : ℝ) (hr : r ≠ 0) :
    r • ((1 / 2 : ℂ) * (L 1 + I * L I) / ((r : ℂ) * u θ)) =
      (1 / 2 : ℂ) * (L (u θ) + I * L (I * u θ)) := by
  have hu0 : u θ ≠ 0 := by
    intro h
    have := norm_mul_u 1 θ
    rw [h] at this
    simp at this
  have hne : (r : ℂ) * u θ ≠ 0 := mul_ne_zero (by exact_mod_cast hr) hu0
  have hre1 : (u θ).re = Real.cos θ := by simp [u, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have him1 : (u θ).im = Real.sin θ := by simp [u, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hre2 : (I * u θ).re = -Real.sin θ := by simp [u, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have him2 : (I * u θ).im = Real.cos θ := by simp [u, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [Complex.real_smul, mul_div_assoc', div_eq_iff hne, lin L (u θ), lin L (I * u θ),
    hre1, him1, hre2, him2]
  simp only [u, Complex.ofReal_neg]
  linear_combination (-(1 / 2 : ℂ) * r * (L 1 + I * L I)) * hcs +
    ((1 / 2 : ℂ) * r * ((Real.sin θ : ℂ) ^ 2 * L 1 - (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * L I)) *
      Complex.I_sq

/-- Key identity: `∫ (∂φ/∂z̄)(w) / w dA(w) = -π φ(0)` for compactly supported `C^1` `φ`. -/
theorem key (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    ∫ w : ℂ, dbar1 φ w / w = -(π : ℂ) * φ 0 := by
  set D := fderiv ℝ φ with hD
  have hDc : Continuous D := hφ.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, tsupport φ ⊆ Metric.closedBall 0 R :=
    hs.isCompact.isBounded.subset_closedBall 0
  set R' : ℝ := max R 0 + 1 with hR'
  have hR'pos : 0 < R' := by positivity
  have hRR' : R < R' := by have := le_max_left R 0; linarith
  have hnot : ∀ x : ℂ, R < ‖x‖ → x ∉ tsupport φ := by
    intro x hx h
    have := hR h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hφout : ∀ x : ℂ, R < ‖x‖ → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (hnot x hx)
  have hDout : ∀ x : ℂ, R < ‖x‖ → D x = 0 := by
    intro x hx
    by_contra h
    exact hnot x hx (support_fderiv_subset ℝ h)
  set Ar : ℝ × ℝ → ℂ := fun p => D ((p.1 : ℂ) * u p.2) (u p.2) with hAr
  set Aθ : ℝ × ℝ → ℂ := fun p => D ((p.1 : ℂ) * u p.2) (I * u p.2) with hAθ
  have hpt : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * u p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_u.comp continuous_snd)
  have hArc : Continuous Ar := (hDc.comp hpt).clm_apply (continuous_u.comp continuous_snd)
  have hAθc : Continuous Aθ :=
    (hDc.comp hpt).clm_apply (continuous_const.mul (continuous_u.comp continuous_snd))
  set S : Set (ℝ × ℝ) := Ioo 0 R' ×ˢ Ioo (-π) π with hS
  have hSsub : S ⊆ Icc 0 R' ×ˢ Icc (-π) π := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcpt : IsCompact (Icc 0 R' ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hInt : ∀ f : ℝ × ℝ → ℂ, Continuous f → IntegrableOn f S := fun f hf =>
    (hf.continuousOn.integrableOn_compact hcpt).mono_set hSsub
  -- polar coordinates
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • (dbar1 φ (Complex.polarCoord.symm p) / Complex.polarCoord.symm p) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (1 / 2 : ℂ) * (Ar p + I * Aθ p) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p hp
    dsimp only
    rw [polar_eq]
    exact pointwise (D ((p.1 : ℂ) * u p.2)) p.1 p.2 (ne_of_gt hp.1)
  rw [hcongr]
  have hrestr : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (1 / 2 : ℂ) * (Ar p + I * Aθ p) =
      ∫ p in S, (1 / 2 : ℂ) * (Ar p + I * Aθ p) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioo_subset_Ioi_self subset_rfl) ?_
    intro p hp
    have h1 : 0 < p.1 := hp.1.1
    have h2 : R' ≤ p.1 := by
      by_contra h
      exact hp.2 ⟨⟨h1, lt_of_not_ge h⟩, hp.1.2⟩
    have hz : D ((p.1 : ℂ) * u p.2) = 0 := by
      apply hDout
      rw [norm_mul_u, abs_of_pos h1]
      linarith
    simp [hAr, hAθ, hz]
  rw [hrestr, integral_const_mul, integral_add (hInt _ hArc) ((hInt _ hAθc).const_mul I),
    integral_const_mul]
  -- the angular part vanishes
  have hθ : ∫ p in S, Aθ p = 0 := by
    have hI := hInt _ hAθc
    rw [Measure.volume_eq_prod] at hI ⊢
    rw [setIntegral_prod _ hI]
    have hz : ∀ r ∈ Ioo (0 : ℝ) R', ∫ θ in Ioo (-π) π, Aθ (r, θ) = 0 := by
      intro r hr
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr.1)
      have hder : ∀ θ : ℝ, HasDerivAt (fun θ => φ ((r : ℂ) * u θ)) ((r : ℂ) * Aθ (r, θ)) θ := by
        intro θ
        have hγ : HasDerivAt (fun θ => (r : ℂ) * u θ) ((r : ℂ) * (I * u θ)) θ :=
          (hasDerivAt_u θ).const_mul (r : ℂ)
        have := (hdiff ((r : ℂ) * u θ)).hasFDerivAt.comp_hasDerivAt θ hγ
        have hk : (r : ℂ) * Aθ (r, θ) = D ((r : ℂ) * u θ) ((r : ℂ) * (I * u θ)) := by
          show (r : ℂ) * D ((r : ℂ) * u θ) (I * u θ) = _
          rw [show (r : ℂ) * (I * u θ) = r • (I * u θ) from (Complex.real_smul).symm, map_smul,
            Complex.real_smul]
        rw [hk]
        exact this
      have hc : Continuous fun θ : ℝ => (r : ℂ) * Aθ (r, θ) :=
        continuous_const.mul (hAθc.comp (Continuous.prodMk continuous_const continuous_id))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ)
        (hc.intervalIntegrable (-π) π)
      have hends : φ ((r : ℂ) * u π) = φ ((r : ℂ) * u (-π)) := by simp [u]
      rw [hends, sub_self, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo] at hftc
      exact (mul_eq_zero.1 hftc).resolve_left hr0
    rw [setIntegral_congr_fun measurableSet_Ioo hz]
    exact integral_zero _ _
  -- the radial part
  have hr : ∫ p in S, Ar p = (2 * π : ℝ) * (-φ 0) := by
    have hI : IntegrableOn (fun z : ℝ × ℝ => Ar z.swap) (Ioo (-π) π ×ˢ Ioo 0 R') := by
      have hc : Continuous fun z : ℝ × ℝ => Ar z.swap := hArc.comp continuous_swap
      have hsub : Ioo (-π) π ×ˢ Ioo 0 R' ⊆ Icc (-π) π ×ˢ Icc 0 R' :=
        prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    rw [Measure.volume_eq_prod] at hI ⊢
    rw [hS, ← setIntegral_prod_swap, setIntegral_prod _ hI]
    have hz : ∀ θ ∈ Ioo (-π) π, ∫ r in Ioo (0 : ℝ) R', Ar ((θ, r).swap) = -φ 0 := by
      intro θ _
      have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => φ ((r : ℂ) * u θ)) (Ar (r, θ)) r := by
        intro r
        have hγ : HasDerivAt (fun r : ℝ => (r : ℂ) * u θ) (u θ) r := by
          simpa using ((hasDerivAt_id r).ofReal_comp).mul_const (u θ)
        exact (hdiff ((r : ℂ) * u θ)).hasFDerivAt.comp_hasDerivAt r hγ
      have hc : Continuous fun r : ℝ => Ar (r, θ) :=
        hArc.comp (Continuous.prodMk continuous_id continuous_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r)
        (hc.intervalIntegrable 0 R')
      have hend : φ ((R' : ℂ) * u θ) = 0 := by
        apply hφout
        rw [norm_mul_u, abs_of_pos hR'pos]
        exact hRR'
      rw [hend, intervalIntegral.integral_of_le hR'pos.le, integral_Ioc_eq_integral_Ioo] at hftc
      simpa using hftc
    rw [setIntegral_congr_fun measurableSet_Ioo hz]
    simp
    left
    rw [max_eq_left (by positivity)]
    push_cast
    ring
  rw [hθ, hr]
  push_cast
  ring

end DbarKey

namespace HartogsGlue

variable {n : ℕ}

/-- Vanishing propagates along complex lines inside a ball. -/
theorem eqOn_zero_ball {f : (Fin n → ℂ) → ℂ} {z a : Fin n → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball z r)) (ha : a ∈ Metric.ball z r)
    (h0 : f =ᶠ[𝓝 a] 0) : EqOn f 0 (Metric.ball z r) := by
  intro w hw
  set φ : ℂ → (Fin n → ℂ) := fun t => a + t • (w - a) with hφ
  have hφd : Differentiable ℂ φ := by
    intro t
    simp only [hφ]
    fun_prop
  have hφc : Continuous φ := hφd.continuous
  set T : Set ℂ := φ ⁻¹' Metric.ball z r with hT
  have hTo : IsOpen T := Metric.isOpen_ball.preimage hφc
  have hTc : Convex ℝ T := by
    intro s hs t ht c d hc hd hcd
    simp only [hT, mem_preimage, hφ] at hs ht ⊢
    have hcv := (convex_ball z r) hs ht hc hd hcd
    convert hcv using 1
    have hcd' : (c : ℂ) + d = 1 := by exact_mod_cast hcd
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Pi.sub_apply]
    linear_combination (-(a i)) * hcd'
  have hg : DifferentiableOn ℂ (f ∘ φ) T := hf.comp hφd.differentiableOn (fun t ht => ht)
  have hga : AnalyticOnNhd ℂ (f ∘ φ) T := hg.analyticOnNhd hTo
  have h0T : (0 : ℂ) ∈ T := by simp [hT, hφ, ha]
  have h1T : (1 : ℂ) ∈ T := by simp [hT, hφ, hw]
  have hev : (f ∘ φ) =ᶠ[𝓝 0] 0 := by
    have htend : Tendsto φ (𝓝 0) (𝓝 a) := by
      have := hφc.tendsto 0
      simpa [hφ] using this
    filter_upwards [htend.eventually h0] with t ht
    simpa using ht
  have := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero hTc.isPreconnected h0T hev h1T
  simpa [hφ] using this

/-- The real line `t ↦ update z k (z k + t v)` has velocity `Pi.single k v`. -/
theorem hasDerivAt_update_line (z : Fin n → ℂ) (k : Fin n) (v : ℂ) :
    HasDerivAt (fun t : ℝ => Function.update z k (z k + (t : ℂ) * v)) (Pi.single k v) 0 := by
  rw [hasDerivAt_pi]
  intro j
  by_cases h : j = k
  · subst h
    simp only [Function.update_self, Pi.single_eq_same]
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (z j)
    simpa using this
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const _ _

theorem deriv_line_eq (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (k : Fin n) (v : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (Function.update z k (z k + (t : ℂ) * v))) 0 =
      fderiv ℝ f z (Pi.single k v) := by
  have hz : Function.update z k (z k + ((0 : ℝ) : ℂ) * v) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f z) (Function.update z k (z k + ((0 : ℝ) : ℂ) * v)) := by
    rw [hz]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_line z k v)).deriv

/-- `∂f/∂z̄_k` in terms of the real Fréchet derivative. -/
theorem wirtingerBar_eq_fderiv {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hf : DifferentiableAt ℝ f z) :
    LeblSCV.Shared.wirtingerBar k f z = (1 / 2 : ℂ) *
      (fderiv ℝ f z (Pi.single k 1) + Complex.I * fderiv ℝ f z (Pi.single k Complex.I)) := by
  have h1 := deriv_line_eq f z k 1 hf
  have h2 := deriv_line_eq f z k Complex.I hf
  simp only [mul_one] at h1
  simp only [LeblSCV.Shared.wirtingerBar]
  rw [h1, h2]

theorem single_I_eq (k : Fin n) :
    (Pi.single k Complex.I : Fin n → ℂ) = Complex.I • (Pi.single k 1 : Fin n → ℂ) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

/-- Holomorphic functions satisfy `∂f/∂z̄_k = 0`. -/
theorem wirtingerBar_eq_zero_of_differentiableAt {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (k : Fin n) : LeblSCV.Shared.wirtingerBar k f z = 0 := by
  rw [wirtingerBar_eq_fderiv k (hf.restrictScalars ℝ), hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [single_I_eq k, map_smul, smul_eq_mul]
  linear_combination ((1 / 2 : ℂ) * fderiv ℂ f z (Pi.single k 1)) * Complex.I_sq

/-- G4 (Cauchy-Riemann): real differentiable with all `∂f/∂z̄_k = 0` implies complex differentiable. -/
theorem differentiableAt_of_wirtingerBar_eq_zero {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (h : ∀ k, LeblSCV.Shared.wirtingerBar k f z = 0) :
    DifferentiableAt ℂ f z := by
  set L := fderiv ℝ f z with hL
  have hI : ∀ k, L (Pi.single k Complex.I) = Complex.I * L (Pi.single k 1) := by
    intro k
    have h0 := h k
    rw [wirtingerBar_eq_fderiv k hf] at h0
    have h2 : L (Pi.single k 1) + Complex.I * L (Pi.single k Complex.I) = 0 := by
      rcases mul_eq_zero.1 h0 with h3 | h3
      · norm_num at h3
      · exact h3
    linear_combination (-Complex.I) * h2 + (L (Pi.single k Complex.I)) * Complex.I_sq
  have hsingle : ∀ k (w : ℂ), L (Pi.single k w) = w * L (Pi.single k 1) := by
    intro k w
    have hw : (Pi.single k w : Fin n → ℂ) =
        w.re • (Pi.single k 1 : Fin n → ℂ) + w.im • (Pi.single k Complex.I : Fin n → ℂ) := by
      ext j
      by_cases hj : j = k
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
        exact (Complex.re_add_im w).symm
      · simp [Pi.single_eq_of_ne hj]
    rw [hw, map_add, map_smul, map_smul, hI k, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im w]
    ring
  let L' : (Fin n → ℂ) →L[ℂ] ℂ := ∑ k, (L (Pi.single k 1)) • ContinuousLinearMap.proj k
  have hLL : L'.restrictScalars ℝ = L := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.coe_restrictScalars']
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, Finset.sum_congr rfl fun k _ => hsingle k (v k)]
    simp [L']
    all_goals (refine Finset.sum_congr rfl fun k _ => ?_; ring)
  exact (hasFDerivAt_of_restrictScalars (𝕜 := ℝ) hf.hasFDerivAt hLL).differentiableAt

theorem wirtingerBar_sub {h₁ h₂ : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (h1 : DifferentiableAt ℝ h₁ z) (h2 : DifferentiableAt ℝ h₂ z) :
    LeblSCV.Shared.wirtingerBar k (fun w => h₁ w - h₂ w) z =
      LeblSCV.Shared.wirtingerBar k h₁ z - LeblSCV.Shared.wirtingerBar k h₂ z := by
  have hd : DifferentiableAt ℝ (fun w => h₁ w - h₂ w) z := h1.sub h2
  have hfd : fderiv ℝ (fun w => h₁ w - h₂ w) z = fderiv ℝ h₁ z - fderiv ℝ h₂ z :=
    (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
  rw [wirtingerBar_eq_fderiv k hd, wirtingerBar_eq_fderiv k h1,
    wirtingerBar_eq_fderiv k h2, hfd]
  simp only [sub_apply]
  ring


end HartogsGlue

namespace DbarN

open HartogsGlue LeblSCV.Shared

variable {n : ℕ}

theorem inf_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

theorem locInt_inv : LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num) ?_
    measurable_inv.aestronglyMeasurable
  refine Eventually.of_forall fun w => ?_
  rw [norm_inv, Real.rpow_neg_one, one_mul]

theorem int_ind (M R : ℝ) :
    Integrable (indicator (Metric.closedBall (0 : ℂ) R) fun w : ℂ => M * ‖w⁻¹‖) := by
  have h := (locInt_inv.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) R)).norm.const_mul M
  exact (show IntegrableOn (fun w : ℂ => M * ‖w⁻¹‖) (Metric.closedBall 0 R) volume from h).integrable_indicator
    measurableSet_closedBall

theorem integrable_K_mul {f : ℂ → ℂ} (hf : Continuous f) {R2 M : ℝ} (hM : ∀ w, ‖f w‖ ≤ M)
    (hfar : ∀ w : ℂ, R2 < ‖w‖ → f w = 0) : Integrable (fun w : ℂ => w⁻¹ * f w) := by
  refine Integrable.mono' (int_ind M R2)
    (measurable_inv.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  by_cases hw : ‖w‖ ≤ R2
  · have hm : w ∈ Metric.closedBall (0 : ℂ) R2 := by rwa [Metric.mem_closedBall, dist_zero_right]
    rw [indicator_of_mem hm]
    show ‖w⁻¹ * f w‖ ≤ M * ‖w⁻¹‖
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM w) (norm_nonneg _)
  · rw [hfar w (lt_of_not_ge hw), mul_zero, norm_zero]
    exact indicator_nonneg (fun w _ => mul_nonneg ((norm_nonneg _).trans (hM 0)) (norm_nonneg _)) w

noncomputable def e (j : Fin n) : Fin n → ℂ := Pi.single j 1

noncomputable def Psi (h : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  (1 / (π : ℂ)) * ∫ w : ℂ, w⁻¹ * h (z - w • e j)

theorem norm_le_of_coord {x : ℂ} (y z : Fin n → ℂ) (j : Fin n) (hy : y = z + x • e j) :
    ‖x‖ ≤ ‖y‖ + ‖z‖ := by
  have h1 : (y - z) j = x := by simp [hy, e]
  calc ‖x‖ = ‖(y - z) j‖ := by rw [h1]
    _ ≤ ‖y - z‖ := norm_le_pi_norm _ j
    _ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _

theorem eq_zero_of_far {h : (Fin n → ℂ) → ℂ} {R : ℝ} (hR : tsupport h ⊆ Metric.closedBall 0 R)
    {y : Fin n → ℂ} (hy : R < ‖y‖) : h y = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hm => ?_
  have := hR hm
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

theorem fderiv_eq_zero_of_far {h : (Fin n → ℂ) → ℂ} {R : ℝ}
    (hR : tsupport h ⊆ Metric.closedBall 0 R) {y : Fin n → ℂ} (hy : R < ‖y‖) :
    fderiv ℝ h y = 0 := by
  by_contra hne
  have := hR (support_fderiv_subset ℝ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

theorem contDiff_Psi {h : (Fin n → ℂ) → ℂ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (j : Fin n) : ContDiff ℝ ∞ (Psi h j) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  rw [contDiff_iff_contDiffAt]
  intro p0
  set G : (Fin n → ℂ) → ℂ → ℂ := fun p x => h (p + x • e j) with hG
  have hgs : ∀ p, ∀ x, p ∈ Metric.ball p0 1 → x ∉ Metric.closedBall (0 : ℂ) (R + ‖p0‖ + 1) →
      G p x = 0 := by
    intro p x hp hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [Metric.mem_ball, dist_eq_norm] at hp
    apply eq_zero_of_far hR
    have h1 := norm_le_of_coord (x := x) (p + x • e j) p j rfl
    have h2 : ‖p‖ ≤ ‖p0‖ + ‖p - p0‖ := by
      calc ‖p‖ = ‖p0 + (p - p0)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (↿G) (Metric.ball p0 1 ×ˢ univ) := by
    apply ContDiff.contDiffOn
    exact hh.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have hc := contDiffOn_convolution_right_with_param (μ := volume) (ContinuousLinearMap.mul ℝ ℂ)
    Metric.isOpen_ball (isCompact_closedBall (0 : ℂ) (R + ‖p0‖ + 1)) hgs locInt_inv hg
  have hca := hc.contDiffAt (x := (p0, (0 : ℂ)))
    (prod_mem_nhds (Metric.ball_mem_nhds p0 one_pos) univ_mem)
  have hcomp := hca.comp (f := fun z : Fin n → ℂ => (z, (0 : ℂ))) p0
    (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℂ))))
  have heq : Psi h j = fun z => (1 / (π : ℂ)) *
      convolution (fun w : ℂ => w⁻¹) (G z) (ContinuousLinearMap.mul ℝ ℂ) volume 0 := by
    funext z
    simp only [Psi, convolution_def, ContinuousLinearMap.mul_apply', hG, zero_sub, neg_smul,
      ← sub_eq_add_neg]
  rw [heq]
  exact contDiffAt_const.mul hcomp

theorem fderiv_Psi_apply {h : (Fin n → ℂ) → ℂ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (j : Fin n) (z d : Fin n → ℂ) :
    Integrable (fun w : ℂ => w⁻¹ * fderiv ℝ h (z - w • e j) d) ∧
    fderiv ℝ (Psi h j) z d = (1 / (π : ℂ)) * ∫ w : ℂ, w⁻¹ * fderiv ℝ h (z - w • e j) d := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hd1 : Differentiable ℝ h := hh.differentiable inf_ne_zero
  have hDc : Continuous (fderiv ℝ h) := hh.continuous_fderiv inf_ne_zero
  obtain ⟨C, hC⟩ := hDc.bounded_above_of_compact_support (hs.fderiv (𝕜 := ℝ))
  obtain ⟨M, hM⟩ := hh.continuous.bounded_above_of_compact_support hs
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set R2 : ℝ := R + ‖z‖ + ‖d‖ + 1 with hR2
  set F : ℝ → ℂ → ℂ := fun t w => w⁻¹ * h (z + t • d - w • e j) with hF
  set F' : ℝ → ℂ → ℂ := fun t w => w⁻¹ * fderiv ℝ h (z + t • d - w • e j) d with hF'
  have hfar : ∀ t : ℝ, t ∈ Metric.ball (0 : ℝ) 1 → ∀ w : ℂ, R2 < ‖w‖ →
      R < ‖z + t • d - w • e j‖ := by
    intro t ht w hw
    have h1 := norm_le_of_coord (x := -w) (z + t • d - w • e j) (z + t • d) j
      (by rw [neg_smul, ← sub_eq_add_neg])
    have ht' : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have h2 : ‖z + t • d‖ ≤ ‖z‖ + ‖d‖ := by
      calc ‖z + t • d‖ ≤ ‖z‖ + ‖t • d‖ := norm_add_le _ _
        _ = ‖z‖ + |t| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖z‖ + ‖d‖ := by gcongr; exact mul_le_of_le_one_left (norm_nonneg d) ht'.le
    rw [norm_neg] at h1
    linarith
  have hbound : ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ w : ℂ,
      ‖F' t w‖ ≤ indicator (Metric.closedBall (0 : ℂ) R2) (fun w : ℂ => (C * ‖d‖) * ‖w⁻¹‖) w := by
    intro t ht w
    by_cases hw : ‖w‖ ≤ R2
    · have hm : w ∈ Metric.closedBall (0 : ℂ) R2 := by rwa [Metric.mem_closedBall, dist_zero_right]
      rw [indicator_of_mem hm]
      show ‖w⁻¹ * fderiv ℝ h (z + t • d - w • e j) d‖ ≤ C * ‖d‖ * ‖w⁻¹‖
      rw [norm_mul, mul_comm (C * ‖d‖)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact ((fderiv ℝ h _).le_opNorm d).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg d))
    · have hz := fderiv_eq_zero_of_far hR (hfar t ht w (lt_of_not_ge hw))
      have : F' t w = 0 := by simp only [hF', hz, zero_apply, mul_zero]
      rw [this, norm_zero]
      exact indicator_nonneg (fun w _ => mul_nonneg (mul_nonneg hC0 (norm_nonneg _))
        (norm_nonneg _)) w
  have hdiffF : ∀ w : ℂ, ∀ t : ℝ, HasDerivAt (fun t => F t w) (F' t w) t := by
    intro w t
    have hl : HasDerivAt (fun t : ℝ => z + t • d - w • e j) d t := by
      simpa using (((hasDerivAt_id t).smul_const d).const_add z).sub_const (w • e j)
    exact ((hd1 _).hasFDerivAt.comp_hasDerivAt t hl).const_mul w⁻¹
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t => measurable_inv.aestronglyMeasurable.mul
      (hh.continuous.comp (by fun_prop : Continuous fun w : ℂ => z + t • d - w • e j)).aestronglyMeasurable
  have hF_int : Integrable (F 0) :=
    integrable_K_mul (f := fun w => h (z + (0 : ℝ) • d - w • e j))
      (hh.continuous.comp (by fun_prop)) (R2 := R2) (fun w => hM _)
      (fun w hw => eq_zero_of_far hR (hfar 0 (Metric.mem_ball_self one_pos) w hw))
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    measurable_inv.aestronglyMeasurable.mul
      ((hDc.comp (by fun_prop : Continuous fun w : ℂ => z + (0 : ℝ) • d - w • e j)).clm_apply
        continuous_const).aestronglyMeasurable
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    (x₀ := (0 : ℝ)) (Metric.ball_mem_nhds 0 one_pos) hF_meas hF_int hF'_meas
    (Eventually.of_forall fun w t ht => hbound t ht w) (int_ind (C * ‖d‖) R2)
    (Eventually.of_forall fun w t _ => hdiffF w t)
  have hPsiD : DifferentiableAt ℝ (Psi h j) z := (contDiff_Psi hh hs j).differentiable inf_ne_zero z
  have hl : HasDerivAt (fun t : ℝ => z + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
  have hP : HasFDerivAt (Psi h j) (fderiv ℝ (Psi h j) z) (z + (0 : ℝ) • d) := by
    simpa using hPsiD.hasFDerivAt
  have H1 := hP.comp_hasDerivAt (0 : ℝ) hl
  have H2 : HasDerivAt (fun t : ℝ => (1 / (π : ℂ)) * ∫ w, F t w) ((1 / (π : ℂ)) * ∫ w, F' 0 w) 0 :=
    hmain.2.const_mul _
  have H3 := H1.unique H2
  have hF'0 : F' 0 = fun w : ℂ => w⁻¹ * fderiv ℝ h (z - w • e j) d := by
    funext w; simp [hF']
  rw [hF'0] at H3 hmain
  exact ⟨hmain.1, H3⟩

theorem wirtingerBar_Psi {h : (Fin n → ℂ) → ℂ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (j k : Fin n) (z : Fin n → ℂ) :
    wirtingerBar k (Psi h j) z = (1 / (π : ℂ)) * ∫ w : ℂ, w⁻¹ * wirtingerBar k h (z - w • e j) := by
  have hPsiD : DifferentiableAt ℝ (Psi h j) z := (contDiff_Psi hh hs j).differentiable inf_ne_zero z
  have hd1 : Differentiable ℝ h := hh.differentiable inf_ne_zero
  obtain ⟨i1, e1⟩ := fderiv_Psi_apply hh hs j z (Pi.single k 1)
  obtain ⟨i2, e2⟩ := fderiv_Psi_apply hh hs j z (Pi.single k I)
  rw [wirtingerBar_eq_fderiv k hPsiD, e1, e2]
  have hcongr : (fun w : ℂ => w⁻¹ * wirtingerBar k h (z - w • e j)) =
      fun w => (1 / 2 : ℂ) * (w⁻¹ * fderiv ℝ h (z - w • e j) (Pi.single k 1)) +
        ((1 / 2 : ℂ) * I) * (w⁻¹ * fderiv ℝ h (z - w • e j) (Pi.single k I)) := by
    funext w
    rw [wirtingerBar_eq_fderiv k (hd1 _)]
    ring
  rw [hcongr, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  ring

theorem fderiv_line {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℝ f) (z : Fin n → ℂ) (j : Fin n)
    (x v : ℂ) : fderiv ℝ (fun x : ℂ => f (z + x • e j)) x v = fderiv ℝ f (z + x • e j) (v • e j) := by
  have hl : HasFDerivAt (fun x : ℂ => z + x • e j)
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (e j)) x :=
    ((hasFDerivAt_id x).smul_const (e j)).const_add z
  have hc := (hf (z + x • e j)).hasFDerivAt.comp x hl
  rw [show (fun x : ℂ => f (z + x • e j)) = f ∘ fun x => z + x • e j from rfl, hc.fderiv]
  simp

theorem Psi_dbar (g : Fin n → (Fin n → ℂ) → ℂ) (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hs : ∀ j, HasCompactSupport (g j))
    (hcompat : ∀ k l : Fin n, wirtingerBar l (g k) = wirtingerBar k (g l)) (j k : Fin n)
    (z : Fin n → ℂ) : wirtingerBar k (Psi (g j) j) z = g k z := by
  rw [wirtingerBar_Psi (hg j) (hs j) j k z, hcompat j k]
  set φ : ℂ → ℂ := fun x => g k (z + x • e j) with hφ
  have hd1 : Differentiable ℝ (g k) := (hg k).differentiable inf_ne_zero
  have hφC : ContDiff ℝ 1 φ := by
    have := (hg k).comp (contDiff_const.add (contDiff_id.smul contDiff_const) :
      ContDiff ℝ ∞ fun x : ℂ => z + x • e j)
    exact this.of_le (by exact_mod_cast le_top)
  obtain ⟨R, hR⟩ := (hs k).isCompact.isBounded.subset_closedBall 0
  have hφS : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + ‖z‖)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    apply eq_zero_of_far hR
    have := norm_le_of_coord (x := x) (z + x • e j) z j rfl
    linarith
  have hdb : ∀ x, DbarKey.dbar1 φ x = wirtingerBar j (g k) (z + x • e j) := by
    intro x
    rw [wirtingerBar_eq_fderiv j (hd1 _), DbarKey.dbar1, hφ, fderiv_line hd1, fderiv_line hd1,
      one_smul, single_I_eq]
    rfl
  have hkey := DbarKey.key φ hφC hφS
  have hint : ∫ w : ℂ, w⁻¹ * wirtingerBar j (g k) (z - w • e j) = -∫ w : ℂ, DbarKey.dbar1 φ w / w := by
    rw [← integral_neg, ← integral_neg_eq_self (fun w : ℂ => -(DbarKey.dbar1 φ w / w))]
    congr 1
    funext w
    rw [hdb, div_neg, neg_neg, div_eq_inv_mul, neg_smul, ← sub_eq_add_neg]
  rw [hint, hkey]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [hφ, zero_smul, add_zero]
  field_simp

theorem Psi_far {h : (Fin n → ℂ) → ℂ} {R : ℝ} (hR : tsupport h ⊆ Metric.closedBall 0 R)
    (j i : Fin n) (hij : i ≠ j) (z : Fin n → ℂ) (hz : R < ‖z i‖) : Psi h j z = 0 := by
  have : ∀ w : ℂ, w⁻¹ * h (z - w • e j) = 0 := by
    intro w
    rw [eq_zero_of_far hR, mul_zero]
    calc R < ‖z i‖ := hz
      _ = ‖(z - w • e j) i‖ := by simp [e, Pi.single_eq_of_ne hij]
      _ ≤ ‖z - w • e j‖ := norm_le_pi_norm _ i
  simp [Psi, this]

theorem entire_zero {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {a : Fin n → ℂ}
    (h0 : f =ᶠ[𝓝 a] 0) : f = 0 := by
  funext w
  have := eqOn_zero_ball (z := a) (r := ‖w - a‖ + 1) hf.differentiableOn
    (Metric.mem_ball_self (by positivity)) h0
  exact this (by rw [Metric.mem_ball, dist_eq_norm]; linarith)

theorem differentiable_of_dbar_zero {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ k z, wirtingerBar k f z = 0) : Differentiable ℂ f := fun z =>
  differentiableAt_of_wirtingerBar_eq_zero (hf.differentiable inf_ne_zero z) (fun k => h k z)


theorem Psi_dbar_self {h : (Fin n → ℂ) → ℂ} (hh : ContDiff ℝ ∞ h) (hs' : HasCompactSupport h)
    (j : Fin n) (z : Fin n → ℂ) : wirtingerBar j (Psi h j) z = h z := by
  set g : Fin n → (Fin n → ℂ) → ℂ := fun _ => h with hgdef
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun _ => hh
  have hs : ∀ j, HasCompactSupport (g j) := fun _ => hs'
  set k := j with hkj
  show wirtingerBar k (Psi (g j) j) z = g k z
  rw [wirtingerBar_Psi (hg j) (hs j) j k z]
  set φ : ℂ → ℂ := fun x => g k (z + x • e j) with hφ
  have hd1 : Differentiable ℝ (g k) := (hg k).differentiable inf_ne_zero
  have hφC : ContDiff ℝ 1 φ := by
    have := (hg k).comp (contDiff_const.add (contDiff_id.smul contDiff_const) :
      ContDiff ℝ ∞ fun x : ℂ => z + x • e j)
    exact this.of_le (by exact_mod_cast le_top)
  obtain ⟨R, hR⟩ := (hs k).isCompact.isBounded.subset_closedBall 0
  have hφS : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + ‖z‖)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    apply eq_zero_of_far hR
    have := norm_le_of_coord (x := x) (z + x • e j) z j rfl
    linarith
  have hdb : ∀ x, DbarKey.dbar1 φ x = wirtingerBar j (g k) (z + x • e j) := by
    intro x
    rw [wirtingerBar_eq_fderiv j (hd1 _), DbarKey.dbar1, hφ, fderiv_line hd1, fderiv_line hd1,
      one_smul, single_I_eq]
    rfl
  have hkey := DbarKey.key φ hφC hφS
  have hint : ∫ w : ℂ, w⁻¹ * wirtingerBar j (g k) (z - w • e j) = -∫ w : ℂ, DbarKey.dbar1 φ w / w := by
    rw [← integral_neg, ← integral_neg_eq_self (fun w : ℂ => -(DbarKey.dbar1 φ w / w))]
    congr 1
    funext w
    rw [hdb, div_neg, neg_neg, div_eq_inv_mul, neg_smul, ← sub_eq_add_neg]
  rw [hint, hkey]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [hφ, zero_smul, add_zero]
  field_simp


end DbarN
end Part0


section Part1

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Complex (I)

namespace DolbForms

open LeblSCV.Shared LeblSCV.Dolbeault HartogsGlue

variable {n : ℕ}

/-- Locality of `∂/∂z̄_k`. -/
theorem wb_congr {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n) (h : f =ᶠ[𝓝 z] g) :
    wirtingerBar k f z = wirtingerBar k g z := by
  have hc : ∀ v : ℂ, Tendsto (fun t : ℝ => Function.update z k (z k + (t : ℂ) * v)) (𝓝 0) (𝓝 z) := by
    intro v
    have hcont : Continuous (fun t : ℝ => Function.update z k (z k + (t : ℂ) * v)) := by
      apply continuous_pi
      intro j
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hj]; exact continuous_const
    simpa using hcont.tendsto 0
  have e1 : (fun t : ℝ => f (Function.update z k (z k + (t : ℂ)))) =ᶠ[𝓝 0]
      (fun t : ℝ => g (Function.update z k (z k + (t : ℂ)))) := by
    filter_upwards [(hc 1).eventually h] with t ht
    simpa using ht
  have e2 : (fun t : ℝ => f (Function.update z k (z k + (t : ℂ) * I))) =ᶠ[𝓝 0]
      (fun t : ℝ => g (Function.update z k (z k + (t : ℂ) * I))) := (hc I).eventually h
  simp only [wirtingerBar]
  rw [e1.deriv_eq, e2.deriv_eq]

theorem wb_zero_of_eventually {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (h : f =ᶠ[𝓝 z] fun _ => 0) : wirtingerBar k f z = 0 := by
  rw [wb_congr k h]; simp [wirtingerBar]

theorem wb_const (k : Fin n) (c : ℂ) (z : Fin n → ℂ) : wirtingerBar k (fun _ => c) z = 0 := by
  simp [wirtingerBar]

/-- `∂/∂z̄_l` of `a(z_m) F(z)` with `l ≠ m`. -/
theorem wb_mul_of_coord {l m : Fin n} (hlm : l ≠ m) (a : ℂ → ℂ) (F : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) :
    wirtingerBar l (fun y => a (y m) * F y) z = a (z m) * wirtingerBar l F z := by
  simp only [wirtingerBar, Function.update_of_ne hlm.symm]
  rw [deriv_const_mul_field', deriv_const_mul_field']
  ring

theorem wb_add {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerBar k (fun w => f w + g w) z = wirtingerBar k f z + wirtingerBar k g z := by
  have hd : DifferentiableAt ℝ (fun w => f w + g w) z := hf.add hg
  rw [wirtingerBar_eq_fderiv k hd, wirtingerBar_eq_fderiv k hf,
    wirtingerBar_eq_fderiv k hg, fderiv_fun_add hf hg]
  simp only [ContinuousLinearMap.add_apply]
  ring

theorem wb_sub {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerBar k (fun w => f w - g w) z = wirtingerBar k f z - wirtingerBar k g z :=
  wirtingerBar_sub k hf hg

theorem wb_const_mul {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n) (c : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    wirtingerBar k (fun w => c * f w) z = c * wirtingerBar k f z := by
  have hd : DifferentiableAt ℝ (fun w => c * f w) z := hf.const_mul c
  rw [wirtingerBar_eq_fderiv k hd, wirtingerBar_eq_fderiv k hf,
    (hf.hasFDerivAt.const_mul c).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem wb_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    wirtingerBar k (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, wirtingerBar k (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wirtingerBar]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (F i) z := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsd : DifferentiableAt ℝ (fun w => ∑ i ∈ s, F i w) z := by
      have := DifferentiableAt.fun_sum (u := s) (A := F) hs
      exact this
    simp only [Finset.sum_insert ha]
    rw [wb_add k (hF a (Finset.mem_insert_self a s)) hsd, ih hs]

/-- On an open set where `f` is differentiable, `∂f/∂z̄_k` is given by the Fréchet derivative. -/
theorem wb_eventually_eq {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) (k : Fin n) {z : Fin n → ℂ} (hz : z ∈ U) :
    wirtingerBar k f =ᶠ[𝓝 z] fun y => (1 / 2 : ℂ) *
      (fderiv ℝ f y (Pi.single k 1) + I * fderiv ℝ f y (Pi.single k I)) := by
  filter_upwards [hU.mem_nhds hz] with y hy
  exact wirtingerBar_eq_fderiv k (hf.differentiableAt (hU.mem_nhds hy))

theorem wb_contDiffOn {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (k : Fin n) : ContDiffOn ℝ ∞ (wirtingerBar k f) U := by
  have hd : DifferentiableOn ℝ f U := hf.differentiableOn (by simp)
  have hfd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun y => (1 / 2 : ℂ) *
      (fderiv ℝ f y (Pi.single k 1) + I * fderiv ℝ f y (Pi.single k I))) U := by
    apply contDiffOn_const.mul
    exact (hfd.clm_apply contDiffOn_const).add (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const))
  intro z hz
  exact (h2 z hz).congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
    (wb_eventually_eq hU hd k hz)) (wirtingerBar_eq_fderiv k (hd.differentiableAt (hU.mem_nhds hz)))

theorem wb_contDiff {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f) (k : Fin n) :
    ContDiff ℝ ∞ (wirtingerBar k f) := by
  rw [← contDiffOn_univ]
  exact wb_contDiffOn isOpen_univ hf.contDiffOn k

/-- Mixed `∂/∂z̄` derivatives commute. -/
theorem wb_comm {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (j k : Fin n) {z : Fin n → ℂ} (hz : z ∈ U) :
    wirtingerBar j (wirtingerBar k f) z = wirtingerBar k (wirtingerBar j f) z := by
  have hd : DifferentiableOn ℝ f U := hf.differentiableOn (by simp)
  have hfd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
  have hfdd : DifferentiableAt ℝ (fun y => fderiv ℝ f y) z :=
    (hfd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hsymm : IsSymmSndFDerivAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have key : ∀ a : Fin n, ∀ v : Fin n → ℂ,
      wirtingerBar a (fun y => fderiv ℝ f y v) z = (1 / 2 : ℂ) *
        (fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) v +
          I * fderiv ℝ (fderiv ℝ f) z (Pi.single a I) v) := by
    intro a v
    have hdv : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z :=
      hfdd.clm_apply (differentiableAt_const v)
    rw [wirtingerBar_eq_fderiv a hdv, fderiv_clm_apply hfdd (differentiableAt_const v)]
    simp
  have e : ∀ a b : Fin n, wirtingerBar a (wirtingerBar b f) z =
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) (Pi.single b 1) +
          I * fderiv ℝ (fderiv ℝ f) z (Pi.single a I) (Pi.single b 1)) +
        I * ((1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) (Pi.single b I) +
          I * fderiv ℝ (fderiv ℝ f) z (Pi.single a I) (Pi.single b I)))) := by
    intro a b
    rw [wb_congr a (wb_eventually_eq hU hd b hz)]
    have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single b 1)) z :=
      hfdd.clm_apply (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single b I)) z :=
      hfdd.clm_apply (differentiableAt_const _)
    have h3 := wb_const_mul (f := fun y => fderiv ℝ f y (Pi.single b 1) +
      I * fderiv ℝ f y (Pi.single b I)) a (1 / 2 : ℂ) (hd1.add (hd2.const_mul I))
    have h4 := wb_add (f := fun y => fderiv ℝ f y (Pi.single b 1))
      (g := fun y => I * fderiv ℝ f y (Pi.single b I)) a hd1 (hd2.const_mul I)
    have h5 := wb_const_mul (f := fun y => fderiv ℝ f y (Pi.single b I)) a I hd2
    rw [h3, h4, h5, key, key]
  rw [e, e, hsymm (Pi.single j 1) (Pi.single k 1), hsymm (Pi.single j I) (Pi.single k 1),
    hsymm (Pi.single j 1) (Pi.single k I), hsymm (Pi.single j I) (Pi.single k I)]
  ring


/-! ### `∂̄` on forms -/

/-- The sign in the definition of `dbar`. -/
noncomputable abbrev sgn (A C : Finset (Fin n)) (k : Fin n) : ℂ :=
  (-1 : ℂ) ^ (A.card + (C.filter (fun j => j < k)).card)

theorem dbar_apply (η : FormCoeffs n) (A C : Finset (Fin n)) (z : Fin n → ℂ) :
    dbar η A C z = ∑ k ∈ C, sgn A C k * wirtingerBar k (η A (C.erase k)) z := rfl

theorem dbar_contDiffOn {U : Set (Fin n → ℂ)} (hU : IsOpen U) {η : FormCoeffs n}
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) (A C : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (dbar η A C) U := by
  have : dbar η A C = fun z => ∑ k ∈ C, sgn A C k * wirtingerBar k (η A (C.erase k)) z := rfl
  rw [this]
  exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (wb_contDiffOn hU (hη _ _) k)

theorem dbar_congr {η η' : FormCoeffs n} {z : Fin n → ℂ}
    (h : ∀ A B, η A B =ᶠ[𝓝 z] η' A B) (A C : Finset (Fin n)) : dbar η A C z = dbar η' A C z := by
  simp only [dbar_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [wb_congr k (h _ _)]

theorem dbar_congr_on {η η' : FormCoeffs n} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (h : ∀ A B, ∀ y ∈ U, η A B y = η' A B y) {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar η A C z = dbar η' A C z :=
  dbar_congr (fun A B => Filter.eventuallyEq_of_mem (hU.mem_nhds hz) (h A B)) A C

theorem dbar_zero_of_eventually {η : FormCoeffs n} {z : Fin n → ℂ}
    (h : ∀ A B, η A B =ᶠ[𝓝 z] fun _ => 0) (A C : Finset (Fin n)) : dbar η A C z = 0 := by
  simp only [dbar_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [wb_zero_of_eventually k (h _ _), mul_zero]

theorem dbar_sub {η η' : FormCoeffs n} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) (hη' : ∀ A B, ContDiffOn ℝ ∞ (η' A B) U)
    {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar (fun A B y => η A B y - η' A B y) A C z = dbar η A C z - dbar η' A C z := by
  simp only [dbar_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wb_sub k (((hη _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
    (((hη' _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))]
  ring

theorem dbar_add {η η' : FormCoeffs n} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) (hη' : ∀ A B, ContDiffOn ℝ ∞ (η' A B) U)
    {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar (fun A B y => η A B y + η' A B y) A C z = dbar η A C z + dbar η' A C z := by
  simp only [dbar_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wb_add k (((hη _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
    (((hη' _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))]
  ring

/-- `∂̄` maps smooth `(p, q)`-forms to smooth `(p, q + 1)`-forms. -/
theorem isSmoothForm_dbar {U : Set (Fin n → ℂ)} (hU : IsOpen U) {p q : ℕ} {om : FormCoeffs n}
    (hω : IsSmoothForm U p q om) : IsSmoothForm U p (q + 1) (dbar om) := by
  refine ⟨dbar_contDiffOn hU hω.1, fun A C hAC z hz => ?_⟩
  simp only [dbar_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hz0 : om A (C.erase k) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy
    apply hω.2 A (C.erase k) _ y hy
    rcases hAC with h | h
    · exact Or.inl h
    · right
      rw [Finset.card_erase_of_mem hk]
      have := Finset.card_pos.2 ⟨k, hk⟩
      omega
  rw [wb_zero_of_eventually k hz0, mul_zero]

theorem filter_erase_lt_of_gt {C : Finset (Fin n)} {j k : Fin n} (hjk : j < k) :
    (C.erase k).filter (fun i => i < j) = C.filter (fun i => i < j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => by subst h; exact absurd (h2.trans hjk) (lt_irrefl _), h1⟩, h2⟩

theorem card_filter_erase_lt {C : Finset (Fin n)} {j k : Fin n} (hj : j ∈ C) (hjk : j < k) :
    ((C.erase j).filter (fun i => i < k)).card + 1 = (C.filter (fun i => i < k)).card := by
  have : (C.erase j).filter (fun i => i < k) = (C.filter (fun i => i < k)).erase j := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [this, Finset.card_erase_add_one]
  simp [hj, hjk]

theorem sgn_antisymm {A C : Finset (Fin n)} {j k : Fin n} (hj : j ∈ C) (hk : k ∈ C) (hjk : j ≠ k) :
    sgn A C k * sgn A (C.erase k) j = -(sgn A C j * sgn A (C.erase j) k) := by
  have key : ∀ j k : Fin n, j ∈ C → j < k →
      sgn A C k * sgn A (C.erase k) j = -(sgn A C j * sgn A (C.erase j) k) := by
    intro j k hj hjk
    simp only [sgn, ← pow_add]
    rw [filter_erase_lt_of_gt hjk, ← card_filter_erase_lt hj hjk]
    have : A.card + (((C.erase j).filter (fun i => i < k)).card + 1) +
        (A.card + (C.filter (fun i => i < j)).card) =
        (A.card + (C.filter (fun i => i < j)).card +
          (A.card + ((C.erase j).filter (fun i => i < k)).card)) + 1 := by ring
    rw [this, pow_succ]
    ring
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k hj h
  · rw [key k j hk h]; ring

/-- `∂̄ ∘ ∂̄ = 0` on smooth forms. -/
theorem dbar_dbar {U : Set (Fin n → ℂ)} (hU : IsOpen U) {η : FormCoeffs n}
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar (dbar η) A C z = 0 := by
  have hdiff : ∀ B k, DifferentiableAt ℝ (wirtingerBar k (η A B)) z := fun B k =>
    ((wb_contDiffOn hU (hη A B) k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  set F : Fin n → Fin n → ℂ := fun k j => sgn A C k * sgn A (C.erase k) j *
    wirtingerBar k (wirtingerBar j (η A ((C.erase k).erase j))) z with hF
  have hexp : dbar (dbar η) A C z = ∑ k ∈ C, ∑ j ∈ C.erase k, F k j := by
    simp only [dbar_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := wb_sum (C.erase k) (F := fun j y => sgn A (C.erase k) j *
      wirtingerBar j (η A ((C.erase k).erase j)) y) k
      (fun j _ => (hdiff _ j).const_mul _)
    rw [show dbar η A (C.erase k) = (fun y => ∑ j ∈ C.erase k, sgn A (C.erase k) j *
      wirtingerBar j (η A ((C.erase k).erase j)) y) from rfl]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wb_const_mul k _ (hdiff _ j), hF]
    ring
  have hanti : ∀ k ∈ C, ∀ j ∈ C.erase k, F k j = -F j k := by
    intro k hk j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hjC : j ∈ C := Finset.mem_of_mem_erase hj
    simp only [hF]
    rw [Finset.erase_right_comm, wb_comm hU (hη A _) k j hz, sgn_antisymm hjC hk hjk]
    ring
  have hswap : ∑ k ∈ C, ∑ j ∈ C.erase k, F k j = ∑ j ∈ C, ∑ k ∈ C.erase j, F k j := by
    apply Finset.sum_comm'
    intro k j
    simp only [Finset.mem_erase]
    tauto
  have hneg : ∑ k ∈ C, ∑ j ∈ C.erase k, F k j = -∑ k ∈ C, ∑ j ∈ C.erase k, F k j := by
    conv_lhs => rw [hswap]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hanti j hj k hk, neg_neg]
  rw [hexp]
  have h2 : (2 : ℂ) * ∑ k ∈ C, ∑ j ∈ C.erase k, F k j = 0 := by
    rw [two_mul]; nth_rewrite 2 [hneg]; ring
  simpa using h2

end DolbForms
end Part1


section Part2

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Complex (I)

namespace DolbDG

open LeblSCV.Shared LeblSCV.Dolbeault HartogsGlue DbarN DolbForms

variable {n : ℕ}

theorem polydisc_eq_pi (w : Fin n → ℂ) (r : Fin n → ℝ) :
    polydisc w r = Set.pi univ fun k => Metric.ball (w k) (r k) := by
  ext z; simp [polydisc, Metric.mem_ball, dist_eq_norm]

theorem isOpen_polydisc (w : Fin n → ℂ) (r : Fin n → ℝ) : IsOpen (polydisc w r) := by
  rw [polydisc_eq_pi]; exact isOpen_set_pi finite_univ fun k _ => Metric.isOpen_ball

theorem polydisc_mono {w : Fin n → ℂ} {s r : Fin n → ℝ} (h : ∀ l, s l ≤ r l) :
    polydisc w s ⊆ polydisc w r := fun z hz l => (hz l).trans_le (h l)

/-- Extension by zero of `χ f` when `tsupport χ ⊆ U` and `f` is smooth on `U`. -/
theorem contDiff_cutoff_mul {χ : (Fin n → ℂ) → ℝ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun y => (χ y : ℂ) * f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
  · have hny : y ∉ tsupport χ := fun h => hy (hsupp h)
    rw [notMem_tsupport_iff_eventuallyEq] at hny
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hny] with x hx
    simp [hx]

theorem hasCompactSupport_cutoff_mul {χ : (Fin n → ℂ) → ℝ} (hχ : HasCompactSupport χ)
    (f : (Fin n → ℂ) → ℂ) : HasCompactSupport (fun y => (χ y : ℂ) * f y) := by
  have h1 : HasCompactSupport (fun y => (χ y : ℂ)) := hχ.comp_left (g := Complex.ofReal) (by simp)
  exact h1.mul_right

/-! ### Product cutoffs -/

/-- Data of a product cutoff on polydiscs `Δ_a(w) ⊂ Δ_b(w)`. -/
structure Cutoff (w : Fin n → ℂ) (a b : Fin n → ℝ) where
  c : Fin n → ℂ → ℝ
  smooth : ∀ l, ContDiff ℝ ∞ (c l)
  one : ∀ l x, ‖x - w l‖ ≤ a l → c l x = 1
  zero : ∀ l x, b l ≤ ‖x - w l‖ → c l x = 0
  tsupp : ∀ l, tsupport (c l) ⊆ Metric.closedBall (w l) ((a l + b l) / 2)

theorem exists_cutoff (w : Fin n → ℂ) (a b : Fin n → ℝ) (ha : ∀ l, 0 < a l)
    (hab : ∀ l, a l < b l) : Nonempty (Cutoff w a b) := by
  let f : ∀ l, ContDiffBump (w l) := fun l =>
    ⟨a l, (a l + b l) / 2, ha l, by linarith [hab l]⟩
  refine ⟨⟨fun l => f l, fun l => (f l).contDiff, fun l x hx => (f l).one_of_mem_closedBall ?_,
    fun l x hx => ?_, fun l => ?_⟩⟩
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  · apply (f l).zero_of_le_dist
    show (a l + b l) / 2 ≤ dist x (w l)
    rw [dist_eq_norm]; linarith [hab l]
  · rw [(f l).tsupport_eq]

namespace Cutoff

variable {w : Fin n → ℂ} {a b : Fin n → ℝ} (C : Cutoff w a b)

/-- The product cutoff `χ(y) = ∏ c_l(y_l)`. -/
noncomputable def χ (y : Fin n → ℂ) : ℝ := ∏ l, C.c l (y l)

theorem contDiff_χ : ContDiff ℝ ∞ C.χ :=
  contDiff_prod fun l _ => (C.smooth l).comp (contDiff_apply ℝ ℂ l)

theorem support_χ_subset : Function.support C.χ ⊆ {y | ∀ l, ‖y l - w l‖ ≤ (a l + b l) / 2} := by
  intro y hy l
  by_contra h
  apply hy
  simp only [χ]
  apply Finset.prod_eq_zero (Finset.mem_univ l)
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have := C.tsupp l hm
  rw [Metric.mem_closedBall, dist_eq_norm] at this
  exact h this

theorem isCompact_closedPolydisc (w : Fin n → ℂ) (r : Fin n → ℝ) :
    IsCompact {y : Fin n → ℂ | ∀ l, ‖y l - w l‖ ≤ r l} := by
  have : {y : Fin n → ℂ | ∀ l, ‖y l - w l‖ ≤ r l} = Set.pi univ fun l => Metric.closedBall (w l) (r l) := by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [this]; exact isCompact_univ_pi fun l => isCompact_closedBall _ _

theorem tsupport_χ_subset : tsupport C.χ ⊆ {y | ∀ l, ‖y l - w l‖ ≤ (a l + b l) / 2} :=
  closure_minimal C.support_χ_subset (isCompact_closedPolydisc w _).isClosed

theorem hasCompactSupport_χ : HasCompactSupport C.χ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedPolydisc w _)
    C.support_χ_subset

theorem tsupport_χ_subset_polydisc (hab : ∀ l, a l < b l) : tsupport C.χ ⊆ polydisc w b := by
  intro y hy l
  have := C.tsupport_χ_subset hy l
  linarith [hab l]

theorem χ_eq_zero_of_not_mem (hab : ∀ l, a l < b l) {y : Fin n → ℂ} (hy : y ∉ polydisc w b) :
    C.χ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (C.tsupport_χ_subset_polydisc hab h)

/-- Off the `m`-th coordinate the cutoff is `1` near points of the slab. -/
theorem χ_eq_slab (m : Fin n) {y : Fin n → ℂ} (hy : ∀ j, j ≠ m → ‖y j - w j‖ < a j) :
    C.χ =ᶠ[𝓝 y] fun y' => C.c m (y' m) := by
  have hopen : IsOpen {y' : Fin n → ℂ | ∀ j, j ≠ m → ‖y' j - w j‖ < a j} := by
    have : {y' : Fin n → ℂ | ∀ j, j ≠ m → ‖y' j - w j‖ < a j} =
        ⋂ j ∈ Finset.univ.erase m, {y' | ‖y' j - w j‖ < a j} := by
      ext y'; simp
    rw [this]
    exact isOpen_biInter_finset fun j _ =>
      isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  simp only [χ]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  rw [Finset.prod_eq_one, mul_one]
  intro j hj
  exact C.one j _ (hy' j (Finset.ne_of_mem_erase hj)).le

theorem χ_eventually_one {y : Fin n → ℂ} (hy : y ∈ polydisc w a) : C.χ =ᶠ[𝓝 y] fun _ => 1 := by
  filter_upwards [(isOpen_polydisc w a).mem_nhds hy] with y' hy'
  simp only [χ]
  exact Finset.prod_eq_one fun j _ => C.one j _ (hy' j).le

end Cutoff

end DolbDG
end Part2


section Part3

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Complex (I)

namespace DolbMain

open LeblSCV.Shared LeblSCV.Dolbeault LeblSCV.Holomorphic HartogsGlue DbarN DolbForms DolbDG

variable {n : ℕ}

/-- Recursive choice of a sequence. -/
theorem exists_seq {α : Type*} (G : ℕ → α → Prop) (R : ℕ → α → α → Prop) (x0 : α)
    (h0 : G 0 x0) (h : ∀ j x, G j x → ∃ y, G (j + 1) y ∧ R j x y) :
    ∃ f : ℕ → α, (∀ j, G j (f j)) ∧ ∀ j, R j (f j) (f (j + 1)) := by
  let F : (j : ℕ) → {x // G j x} := fun j => Nat.rec ⟨x0, h0⟩
    (fun j x => ⟨Classical.choose (h j x.1 x.2), (Classical.choose_spec (h j x.1 x.2)).1⟩) j
  exact ⟨fun j => (F j).1, fun j => (F j).2,
    fun j => (Classical.choose_spec (h j (F j).1 (F j).2)).2⟩

/-- The complex line through `z` in direction `e_k`. -/
theorem differentiable_line (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun ξ : ℂ => Function.update z k (z k + ξ)) := by
  rw [differentiable_pi]
  intro j
  by_cases hj : j = k
  · subst hj; simp only [Function.update_self]; fun_prop
  · simp only [Function.update_of_ne hj]; exact differentiable_const _

theorem continuous_line (z : Fin n → ℂ) (k : Fin n) :
    Continuous (fun ξ : ℂ => Function.update z k (z k + ξ)) :=
  (differentiable_line z k).continuous

/-- Separate complex differentiability gives `∂f/∂z̄_k = 0`. -/
theorem wb_eq_zero_of_sep {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {k : Fin n}
    (h : DifferentiableAt ℂ (fun ξ : ℂ => f (Function.update z k (z k + ξ))) 0) :
    wirtingerBar k f z = 0 := by
  set φ : ℂ → ℂ := fun ξ => f (Function.update z k (z k + ξ)) with hφ
  have h1 : HasDerivAt (fun t : ℝ => φ (t : ℂ)) (deriv φ 0) 0 := by
    have := h.hasDerivAt.comp_ofReal (z := 0)
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => φ ((t : ℂ) * I)) (deriv φ 0 * I) 0 := by
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
    have hφ0 : HasDerivAt φ (deriv φ 0) (((0 : ℝ) : ℂ) * I) := by
      simpa using h.hasDerivAt
    exact hφ0.comp (0 : ℝ) hl
  simp only [wirtingerBar]
  change (1 / 2 : ℂ) * (deriv (fun t : ℝ => φ (t : ℂ)) 0 +
    I * deriv (fun t : ℝ => φ ((t : ℂ) * I)) 0) = 0
  rw [h1.deriv, h2.deriv]
  have : I * (deriv φ 0 * I) = -deriv φ 0 := by rw [mul_comm, mul_assoc, Complex.I_mul_I]; ring
  rw [this]; ring

theorem isHolomorphicOn_of_differentiableAt {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (h : ∀ z ∈ U, DifferentiableAt ℂ f z) : IsHolomorphicOn f U := by
  refine ⟨fun p hp => ?_, fun z hz k => ?_⟩
  · have hc : ContinuousAt f p := (h p hp).continuousAt
    have : ∀ᶠ w in 𝓝 p, ‖f w‖ ≤ ‖f p‖ + 1 := by
      have := hc.norm.eventually (gt_mem_nhds (lt_add_one ‖f p‖))
      filter_upwards [this] with w hw using hw.le
    exact ⟨_, this, ‖f p‖ + 1, fun w hw => hw.1⟩
  · have hz' : Function.update z k (z k + 0) = z := by simp
    have := (h z hz)
    rw [← hz'] at this
    exact this.comp (0 : ℂ) ((differentiable_line z k) 0)

/-- Uniform limits of holomorphic functions are holomorphic (Definition 1.1.2 sense). -/
theorem holo_limit {U : Set (Fin n → ℂ)} (hU : IsOpen U) {F : ℕ → (Fin n → ℂ) → ℂ}
    {f : (Fin n → ℂ) → ℂ} (hF : ∀ N, ∀ z ∈ U, DifferentiableAt ℂ (F N) z)
    (hconv : TendstoUniformlyOn F f atTop U) : IsHolomorphicOn f U := by
  refine ⟨fun p hp => ?_, fun z hz k => ?_⟩
  · obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hconv 1 one_pos).exists
    obtain ⟨_, hb, M, hM⟩ := (isHolomorphicOn_of_differentiableAt (hF N)).1 p hp
    refine ⟨_, hb, M + 1, fun w hw => ?_⟩
    have h1 := hN w hw.2
    have h2 := hM w hw
    rw [dist_eq_norm] at h1
    calc ‖f w‖ = ‖F N w - (F N w - f w)‖ := by ring_nf
      _ ≤ ‖F N w‖ + ‖F N w - f w‖ := norm_sub_le _ _
      _ ≤ M + 1 := by
        have : ‖F N w - f w‖ = ‖f w - F N w‖ := norm_sub_rev _ _
        linarith
  · set L := fun ξ : ℂ => Function.update z k (z k + ξ) with hL
    have hL0 : L 0 = z := by simp [hL]
    obtain ⟨r, hr, hrU⟩ : ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ L ⁻¹' U := by
      have : L ⁻¹' U ∈ 𝓝 (0 : ℂ) := (continuous_line z k).continuousAt.preimage_mem_nhds
        (by simpa [hL] using hU.mem_nhds hz)
      exact Metric.mem_nhds_iff.1 this
    have hdiff : ∀ N, DifferentiableOn ℂ (fun ξ => F N (L ξ)) (Metric.ball 0 r) := by
      intro N ξ hξ
      exact ((hF N (L ξ) (hrU hξ)).comp ξ ((differentiable_line z k) ξ)).differentiableWithinAt
    have hconv' : TendstoUniformlyOn (fun N ξ => F N (L ξ)) (fun ξ => f (L ξ)) atTop
        (Metric.ball 0 r) := (hconv.comp L).mono hrU
    have hd := (hconv'.tendstoLocallyUniformlyOn).differentiableOn
      (Eventually.of_forall hdiff) Metric.isOpen_ball
    exact hd.differentiableAt (Metric.ball_mem_nhds 0 hr)

/-- Holomorphic functions are smooth with vanishing `∂/∂z̄` (from the platform results). -/
theorem holo_smooth {U : Set (Fin n → ℂ)} (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ}
    (hf : IsHolomorphicOn f U) :
    ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, ∀ k, wirtingerBar k f z = 0 :=
  ⟨(holomorphic_contDiff_and_wirtinger_holomorphic hU hf).1,
    fun z hz k => wb_eq_zero_of_sep (hf.2 z hz k)⟩


theorem closure_polydisc_subset (a : Fin n → ℂ) (r : Fin n → ℝ) :
    closure (polydisc a r) ⊆ {y | ∀ l, ‖y l - a l‖ ≤ r l} :=
  closure_minimal (fun y hy l => (hy l).le) (Cutoff.isCompact_closedPolydisc a r).isClosed

/-- Polynomial approximation of holomorphic functions on a smaller polydisc. -/
theorem poly_approx {a : Fin n → ℂ} {R r : Fin n → ℝ} (hR : ∀ l, 0 < R l) (hRr : ∀ l, R l < r l)
    {h : (Fin n → ℂ) → ℂ} (hh : ∀ z ∈ polydisc a r, DifferentiableAt ℂ h z) {ε : ℝ}
    (hε : 0 < ε) : ∃ Q : (Fin n → ℂ) → ℂ, Differentiable ℂ Q ∧ ContDiff ℝ ∞ Q ∧
      ∀ z ∈ polydisc a R, ‖h z - Q z‖ ≤ ε := by
  set ρ : Fin n → ℝ := fun l => (R l + r l) / 2 with hρ
  have hρpos : ∀ l, 0 < ρ l := fun l => by simp only [hρ]; linarith [hR l, hRr l]
  have hρr : ∀ l, ρ l < r l := fun l => by simp only [hρ]; linarith [hRr l]
  have hRρ : ∀ l, R l < ρ l := fun l => by simp only [hρ]; linarith [hRr l]
  have hcl : closure (polydisc a ρ) ⊆ polydisc a r := fun y hy l =>
    (closure_polydisc_subset a ρ hy l).trans_lt (hρr l)
  have hcont : ContinuousOn h (closure (polydisc a ρ)) := fun y hy =>
    (hh y (hcl hy)).continuousAt.continuousWithinAt
  have hhol : IsHolomorphicOn h (polydisc a ρ) :=
    isHolomorphicOn_of_differentiableAt fun z hz =>
      hh z (polydisc_mono (fun l => (hρr l).le) hz)
  obtain ⟨c, hconv, hsum⟩ := (power_series_on_polydisc a ρ hρpos).1 h hcont hhol
  set K := {y : Fin n → ℂ | ∀ l, ‖y l - a l‖ ≤ R l} with hK
  have hKρ : K ⊆ polydisc a ρ := fun y hy l => (hy l).trans_lt (hRρ l)
  obtain ⟨S, hS⟩ := hconv K hKρ (Cutoff.isCompact_closedPolydisc a R)
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hS ε hε)
  refine ⟨fun z => ∑ α ∈ s0, powerSeriesTerm c a α z, ?_, ?_, fun z hz => ?_⟩
  · simp only [powerSeriesTerm]; fun_prop
  · simp only [powerSeriesTerm]
    exact ContDiff.sum fun α _ => contDiff_const.mul
      (contDiff_prod fun l _ => ((contDiff_apply ℝ ℂ l).sub contDiff_const).pow _)
  have hzK : z ∈ K := fun l => (hz l).le
  have hsz : HasSum (fun α => powerSeriesTerm c a α z) (h z) := hsum z (hKρ hzK)
  have hSz : Tendsto (fun s : Finset (Fin n → ℕ) => ∑ α ∈ s, ‖powerSeriesTerm c a α z‖) atTop
      (𝓝 (S z)) := hS.tendsto_at hzK
  have hd := hs0 s0 le_rfl z hzK
  rw [Real.dist_eq] at hd
  have key : ‖h z - ∑ α ∈ s0, powerSeriesTerm c a α z‖ ≤
      S z - ∑ α ∈ s0, ‖powerSeriesTerm c a α z‖ := by
    refine le_of_tendsto_of_tendsto ((hsz.sub_const _).norm) (hSz.sub_const _) ?_
    filter_upwards [Filter.eventually_ge_atTop s0] with s hs
    rw [← Finset.sum_sdiff hs, ← Finset.sum_sdiff hs (f := fun α => ‖powerSeriesTerm c a α z‖)]
    simp only [add_sub_cancel_right]
    exact norm_sum_le _ _
  have := abs_lt.1 hd
  linarith


/-! ### Exhaustion of a possibly unbounded polydisc -/

open scoped ENNReal

/-- Exhaustion radii: `j + 1` in an unbounded factor, `ρ (1 - 1/(j+2))` in a bounded one. -/
noncomputable def Rad (ρ : Fin n → ℝ≥0∞) (j : ℕ) (l : Fin n) : ℝ :=
  if ρ l = ⊤ then (j : ℝ) + 1 else (ρ l).toReal * (1 - 1 / ((j : ℝ) + 2))

variable {ρ : Fin n → ℝ≥0∞}

theorem toReal_pos_of {l : Fin n} (hρ : ∀ l, 0 < ρ l) (h : ρ l ≠ ⊤) : 0 < (ρ l).toReal :=
  ENNReal.toReal_pos (hρ l).ne' h

theorem Rad_pos (hρ : ∀ l, 0 < ρ l) (j : ℕ) (l : Fin n) : 0 < Rad ρ j l := by
  unfold Rad
  split_ifs with h
  · positivity
  · apply mul_pos (toReal_pos_of hρ h)
    have : 1 / ((j : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    linarith

theorem Rad_lt_succ (hρ : ∀ l, 0 < ρ l) (j : ℕ) (l : Fin n) : Rad ρ j l < Rad ρ (j + 1) l := by
  unfold Rad
  split_ifs with h
  · push_cast; linarith
  · apply mul_lt_mul_of_pos_left _ (toReal_pos_of hρ h)
    have : 1 / ((((j + 1 : ℕ)) : ℝ) + 2) < 1 / ((j : ℝ) + 2) := by
      apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
    linarith

theorem Rad_mono (hρ : ∀ l, 0 < ρ l) {j j' : ℕ} (h : j ≤ j') (l : Fin n) :
    Rad ρ j l ≤ Rad ρ j' l :=
  (strictMono_nat_of_lt_succ (fun j => Rad_lt_succ hρ j l)).monotone h

theorem Rad_lt_rho (hρ : ∀ l, 0 < ρ l) (j : ℕ) (l : Fin n) : ENNReal.ofReal (Rad ρ j l) < ρ l := by
  by_cases h : ρ l = ⊤
  · rw [h]; exact ENNReal.ofReal_lt_top
  · rw [ENNReal.ofReal_lt_iff_lt_toReal (Rad_pos hρ j l).le h]
    unfold Rad
    rw [if_neg h]
    have hT := toReal_pos_of hρ h
    have : 0 < 1 / ((j : ℝ) + 2) := by positivity
    nlinarith

theorem edist_eq_ofReal (x y : ℂ) : edist x y = ENNReal.ofReal ‖x - y‖ := by
  rw [edist_dist, dist_eq_norm]

theorem polydisc_Rad_subset (hρ : ∀ l, 0 < ρ l) (a : Fin n → ℂ) (j : ℕ) :
    polydisc a (Rad ρ j) ⊆ {z | ∀ k, edist (z k) (a k) < ρ k} := by
  intro z hz k
  rw [edist_eq_ofReal]
  exact ((ENNReal.ofReal_lt_ofReal_iff (Rad_pos hρ j k)).2 (hz k)).trans (Rad_lt_rho hρ j k)

theorem polydisc_Rad_mono (hρ : ∀ l, 0 < ρ l) (a : Fin n → ℂ) {j j' : ℕ} (h : j ≤ j') :
    polydisc a (Rad ρ j) ⊆ polydisc a (Rad ρ j') :=
  polydisc_mono fun l => Rad_mono hρ h l

theorem exists_Rad (hρ : ∀ l, 0 < ρ l) (a : Fin n → ℂ) {z : Fin n → ℂ}
    (hz : z ∈ {z : Fin n → ℂ | ∀ k, edist (z k) (a k) < ρ k}) :
    ∃ j, z ∈ polydisc a (Rad ρ j) := by
  have hev : ∀ l, ∀ᶠ j in atTop, ‖z l - a l‖ < Rad ρ j l := by
    intro l
    by_cases h : ρ l = ⊤
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖z l - a l‖
      filter_upwards [eventually_ge_atTop N] with j hj
      unfold Rad; rw [if_pos h]
      have : (N : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    · set d := ‖z l - a l‖ with hd
      set T := (ρ l).toReal with hT
      have hdT : d < T := by
        have := hz l
        rw [edist_eq_ofReal, ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg _) h] at this
        exact this
      have hTd : 0 < T - d := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (T / (T - d))
      filter_upwards [eventually_ge_atTop N] with j hj
      unfold Rad; rw [if_neg h]
      have hj' : T / (T - d) < (j : ℝ) + 2 := by
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [div_lt_iff₀ hTd] at hj'
      have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      rw [mul_sub, mul_one, mul_one_div]
      have : T / ((j : ℝ) + 2) < T - d := by
        rw [div_lt_iff₀ hpos]; linarith
      linarith
  obtain ⟨j, hj⟩ := (Filter.eventually_all.2 hev).exists
  exact ⟨j, hj⟩


/-! ### The exhaustion argument -/

theorem IsSmoothForm.mono' {U V : Set (Fin n → ℂ)} {p q : ℕ} {η : FormCoeffs n} (h : U ⊆ V)
    (hη : IsSmoothForm V p q η) : IsSmoothForm U p q η :=
  ⟨fun A B => (hη.1 A B).mono h, fun A B hAB z hz => hη.2 A B hAB z (h hz)⟩

/-- The `j`-th exhausting polydisc. -/
abbrev PP (a : Fin n → ℂ) (ρ : Fin n → ℝ≥0∞) (j : ℕ) : Set (Fin n → ℂ) := polydisc a (Rad ρ j)

/-- A solution of `∂̄u = η` on `P_{j+1}`. -/
def Good (a : Fin n → ℂ) (ρ : Fin n → ℝ≥0∞) (η : FormCoeffs n) (p q : ℕ) (j : ℕ)
    (u : FormCoeffs n) : Prop :=
  IsSmoothForm (PP a ρ (j + 1)) p (q - 1) u ∧
    ∀ A B : Finset (Fin n), ∀ z ∈ PP a ρ (j + 1), dbar u A B z = η A B z

theorem conclude (hρ : ∀ l, 0 < ρ l) (a : Fin n → ℂ) {p q : ℕ} {η : FormCoeffs n}
    (F : ℕ → FormCoeffs n)
    (hF : ∀ j, IsSmoothForm (PP a ρ j) p (q - 1) (F j) ∧
      ∀ A B : Finset (Fin n), ∀ z ∈ PP a ρ j, dbar (F j) A B z = η A B z)
    (om : FormCoeffs n) (hom : ∀ j A B, ∀ z ∈ PP a ρ j, om A B z = F j A B z) :
    IsSmoothForm {z | ∀ k, edist (z k) (a k) < ρ k} p (q - 1) om ∧
      ∀ A B : Finset (Fin n), ∀ z ∈ {z : Fin n → ℂ | ∀ k, edist (z k) (a k) < ρ k},
        dbar om A B z = η A B z := by
  refine ⟨⟨fun A B z hz => ?_, fun A B hAB z hz => ?_⟩, fun A B z hz => ?_⟩
  · obtain ⟨j, hj⟩ := exists_Rad hρ a hz
    have hopen := isOpen_polydisc a (Rad ρ j)
    have h1 : ContDiffAt ℝ ∞ (F j A B) z := ((hF j).1.1 A B).contDiffAt (hopen.mem_nhds hj)
    have h2 : F j A B =ᶠ[𝓝 z] om A B :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hj) fun y hy => (hom j A B y hy).symm
    exact (h1.congr_of_eventuallyEq h2.symm).contDiffWithinAt
  · obtain ⟨j, hj⟩ := exists_Rad hρ a hz
    rw [hom j A B z hj]; exact (hF j).1.2 A B hAB z hj
  · obtain ⟨j, hj⟩ := exists_Rad hρ a hz
    rw [dbar_congr_on (isOpen_polydisc a (Rad ρ j)) (hom j) hj, (hF j).2 A B z hj]

theorem step_ge2 (hρ : ∀ l, 0 < ρ l) (a : Fin n → ℂ) {p q : ℕ} (hq : 2 ≤ q) {η : FormCoeffs n}
    (j : ℕ) {u om : FormCoeffs n} (hu : Good a ρ η p q (j + 1) u) (hom : Good a ρ η p q j om) :
    ∃ om', Good a ρ η p q (j + 1) om' ∧ ∀ A B, ∀ z ∈ PP a ρ j, om' A B z = om A B z := by
  set U := PP a ρ (j + 1) with hUdef
  have hU : IsOpen U := isOpen_polydisc _ _
  have hUsub : U ⊆ PP a ρ (j + 1 + 1) := polydisc_Rad_mono hρ a (by omega)
  set d : FormCoeffs n := fun A B y => u A B y - om A B y with hddef
  have hus : ∀ A B, ContDiffOn ℝ ∞ (u A B) U := fun A B => (hu.1.1 A B).mono hUsub
  have hd : IsSmoothForm U p (q - 1) d :=
    ⟨fun A B => (hus A B).sub (hom.1.1 A B), fun A B h z hz => by
      simp only [hddef]; rw [hu.1.2 A B h z (hUsub hz), hom.1.2 A B h z hz, sub_self]⟩
  have hdcl : IsDbarClosed U d := fun A B z hz => by
    rw [hddef, dbar_sub hU hus hom.1.1 hz, hu.2 A B z (hUsub hz), hom.2 A B z hz, sub_self]
  set M : Fin n → ℝ := fun l => (Rad ρ j l + Rad ρ (j + 1) l) / 2 with hMdef
  have hjM : ∀ l, Rad ρ j l < M l := fun l => by simp only [hMdef]; linarith [Rad_lt_succ hρ j l]
  have hM1 : ∀ l, M l < Rad ρ (j + 1) l := fun l => by
    simp only [hMdef]; linarith [Rad_lt_succ hρ j l]
  have hMpos : ∀ l, 0 < M l := fun l => (Rad_pos hρ j l).trans (hjM l)
  obtain ⟨γ, hγ, hγd⟩ := LeblSCV.Dolbeault.dolbeault_grothendieck a M (Rad ρ (j + 1)) hMpos hM1 p (q - 1)
    (by omega) d hd hdcl
  obtain ⟨C⟩ := exists_cutoff a (Rad ρ j) M (Rad_pos hρ j) hjM
  set cg : FormCoeffs n := fun A B y => (C.χ y : ℂ) * γ A B y with hcgdef
  have hcgs : ∀ A B, ContDiff ℝ ∞ (cg A B) := fun A B =>
    contDiff_cutoff_mul (isOpen_polydisc a M) C.contDiff_χ (C.tsupport_χ_subset_polydisc hjM)
      (hγ.1 A B)
  have hcgform : IsSmoothForm univ p (q - 1 - 1) cg := by
    refine ⟨fun A B => (hcgs A B).contDiffOn, fun A B h y _ => ?_⟩
    simp only [hcgdef]
    by_cases hy : y ∈ polydisc a M
    · rw [hγ.2 A B h y hy, mul_zero]
    · rw [C.χ_eq_zero_of_not_mem hjM hy]; simp
  have hdcg : IsSmoothForm univ p (q - 1) (dbar cg) := by
    have := isSmoothForm_dbar isOpen_univ hcgform
    rwa [show q - 1 - 1 + 1 = q - 1 by omega] at this
  have hdcgU : ∀ A B, ContDiffOn ℝ ∞ (dbar cg A B) (PP a ρ (j + 1 + 1)) := fun A B =>
    (hdcg.1 A B).mono (subset_univ _)
  refine ⟨fun A B y => u A B y - dbar cg A B y, ⟨⟨fun A B => (hu.1.1 A B).sub (hdcgU A B),
    fun A B h z hz => ?_⟩, fun A B z hz => ?_⟩, fun A B z hz => ?_⟩
  · simp only; rw [hu.1.2 A B h z hz, hdcg.2 A B h z (mem_univ _), sub_zero]
  · rw [dbar_sub (isOpen_polydisc _ _) hu.1.1 hdcgU hz, hu.2 A B z hz,
      dbar_dbar isOpen_univ (fun A B => (hcgs A B).contDiffOn) (mem_univ z), sub_zero]
  · have hzM : z ∈ polydisc a M := polydisc_mono (fun l => (hjM l).le) hz
    have h1 : dbar cg A B z = dbar γ A B z := dbar_congr (fun A' B' => by
      filter_upwards [C.χ_eventually_one hz] with y hy
      simp [hcgdef, hy]) A B
    simp only
    rw [h1, hγd A B z hzM]
    simp [hddef]


/-- A closed `(p,0)`-form coefficient is holomorphic. -/
theorem differentiableAt_of_closed0 {U : Set (Fin n → ℂ)} (hU : IsOpen U) {d : FormCoeffs n}
    (hd : ∀ A B, ContDiffOn ℝ ∞ (d A B) U) (hcl : IsDbarClosed U d) (A : Finset (Fin n))
    {z : Fin n → ℂ} (hz : z ∈ U) : DifferentiableAt ℂ (d A ∅) z := by
  apply differentiableAt_of_wirtingerBar_eq_zero
    (((hd A ∅).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
  intro l
  have h := hcl A {l} z hz
  rw [dbar_apply, Finset.sum_singleton, Finset.erase_singleton] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 (pow_ne_zero _ (by norm_num))
  · exact h1

theorem step_one (hρ : ∀ l, 0 < ρ l) (a : Fin n → ℂ) {p : ℕ} {η : FormCoeffs n}
    (j : ℕ) {u om : FormCoeffs n} (hu : Good a ρ η p 1 (j + 1) u) (hom : Good a ρ η p 1 j om) :
    ∃ om', Good a ρ η p 1 (j + 1) om' ∧
      ∀ A B, ∀ z ∈ PP a ρ j, ‖om' A B z - om A B z‖ ≤ (1 / 2 : ℝ) ^ j := by
  set U := PP a ρ (j + 1) with hUdef
  have hU : IsOpen U := isOpen_polydisc _ _
  have hUsub : U ⊆ PP a ρ (j + 1 + 1) := polydisc_Rad_mono hρ a (by omega)
  set d : FormCoeffs n := fun A B y => u A B y - om A B y with hddef
  have hus : ∀ A B, ContDiffOn ℝ ∞ (u A B) U := fun A B => (hu.1.1 A B).mono hUsub
  have hds : ∀ A B, ContDiffOn ℝ ∞ (d A B) U := fun A B => (hus A B).sub (hom.1.1 A B)
  have hdcl : IsDbarClosed U d := fun A B z hz => by
    rw [hddef, dbar_sub hU hus hom.1.1 hz, hu.2 A B z (hUsub hz), hom.2 A B z hz, sub_self]
  have hQ : ∀ A : Finset (Fin n), ∃ Q : (Fin n → ℂ) → ℂ, Differentiable ℂ Q ∧ ContDiff ℝ ∞ Q ∧
      ∀ z ∈ PP a ρ j, ‖d A ∅ z - Q z‖ ≤ (1 / 2 : ℝ) ^ j := fun A =>
    poly_approx (Rad_pos hρ j) (Rad_lt_succ hρ j)
      (fun z hz => differentiableAt_of_closed0 hU hds hdcl A hz) (by positivity)
  choose Q hQd hQs hQa using hQ
  set Qf : FormCoeffs n := fun A B => if B = ∅ ∧ A.card = p then Q A else fun _ => 0 with hQfdef
  have hQfs : ∀ A B, ContDiff ℝ ∞ (Qf A B) := by
    intro A B; simp only [hQfdef]; split_ifs
    · exact hQs A
    · exact contDiff_const
  have hQfw : ∀ A B k y, wirtingerBar k (Qf A B) y = 0 := by
    intro A B k y; simp only [hQfdef]; split_ifs
    · exact wirtingerBar_eq_zero_of_differentiableAt (hQd A y) k
    · exact wb_const k 0 y
  have hdQ : ∀ A C y, dbar Qf A C y = 0 := fun A C y => by
    rw [dbar_apply]; exact Finset.sum_eq_zero fun k _ => by rw [hQfw, mul_zero]
  have hQfU : ∀ A B, ContDiffOn ℝ ∞ (Qf A B) (PP a ρ (j + 1 + 1)) := fun A B =>
    (hQfs A B).contDiffOn
  refine ⟨fun A B y => u A B y - Qf A B y, ⟨⟨fun A B => (hu.1.1 A B).sub (hQfU A B),
    fun A B h z hz => ?_⟩, fun A B z hz => ?_⟩, fun A B z hz => ?_⟩
  · have hc : ¬(B = ∅ ∧ A.card = p) := by
      rintro ⟨rfl, hA⟩; rcases h with h | h
      · exact h hA
      · exact h rfl
    simp only [hQfdef, hc, if_false]; rw [hu.1.2 A B h z hz, sub_zero]
  · rw [dbar_sub (isOpen_polydisc _ _) hu.1.1 hQfU hz, hu.2 A B z hz, hdQ, sub_zero]
  · have hzU : z ∈ U := polydisc_Rad_mono hρ a (by omega) hz
    by_cases hc : B = ∅ ∧ A.card = p
    · obtain ⟨rfl, hA⟩ := hc
      have hQf : Qf A ∅ = Q A := by simp [hQfdef, hA]
      show ‖u A ∅ z - Qf A ∅ z - om A ∅ z‖ ≤ _
      rw [hQf]
      have := hQa A z hz
      simp only [hddef] at this
      calc ‖u A ∅ z - Q A z - om A ∅ z‖ = ‖u A ∅ z - om A ∅ z - Q A z‖ := by ring_nf
        _ ≤ _ := this
    · have hw : A.card ≠ p ∨ B.card ≠ 1 - 1 := by
        by_contra hcon; push_neg at hcon
        exact hc ⟨Finset.card_eq_zero.1 hcon.2, hcon.1⟩
      simp only [hQfdef, hc, if_false]
      rw [hu.1.2 A B hw z (hUsub hzU), hom.1.2 A B hw z hzU]
      simp


theorem limit_one (hρ : ∀ l, 0 < ρ l) (a : Fin n → ℂ) {p : ℕ} {η : FormCoeffs n}
    (f : ℕ → FormCoeffs n) (hf : ∀ j, Good a ρ η p 1 j (f j))
    (hrel : ∀ j A B, ∀ z ∈ PP a ρ j, ‖f (j + 1) A B z - f j A B z‖ ≤ (1 / 2 : ℝ) ^ j) :
    ∃ F : ℕ → FormCoeffs n, (∀ j, IsSmoothForm (PP a ρ j) p (1 - 1) (F j) ∧
      ∀ A B : Finset (Fin n), ∀ z ∈ PP a ρ j, dbar (F j) A B z = η A B z) ∧
      ∃ om : FormCoeffs n, ∀ j A B, ∀ z ∈ PP a ρ j, om A B z = F j A B z := by
  -- increments and their sum
  set D : ℕ → ℕ → FormCoeffs n := fun j i A B z => f (j + i + 1) A B z - f (j + i) A B z with hD
  set T : ℕ → FormCoeffs n := fun j A B z => ∑' i, D j i A B z with hT
  have hsub : ∀ j m, j ≤ m → PP a ρ j ⊆ PP a ρ m := fun j m h => polydisc_Rad_mono hρ a h
  have hbound : ∀ j A B i, ∀ z ∈ PP a ρ j, ‖D j i A B z‖ ≤ (1 / 2 : ℝ) ^ i := by
    intro j A B i z hz
    refine (hrel (j + i) A B z (hsub j (j + i) (by omega) hz)).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hsum : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htele : ∀ j A B N z, f (j + N) A B z = f j A B z + ∑ i ∈ Finset.range N, D j i A B z := by
    intro j A B N z
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc (f j A B z), ← ih]
      simp only [hD]
      rw [show j + (N + 1) = j + N + 1 by omega]
      ring
  have hunif : ∀ j A B, TendstoUniformlyOn (fun N z => ∑ i ∈ Finset.range N, D j i A B z)
      (T j A B) atTop (PP a ρ j) := fun j A B =>
    tendstoUniformlyOn_tsum_nat hsum fun i z hz => hbound j A B i z hz
  -- the limit
  set om : FormCoeffs n := fun A B z => limUnder atTop (fun m => f m A B z) with homdef
  have hlim : ∀ j A B, ∀ z ∈ PP a ρ j, om A B z = f j A B z + T j A B z := by
    intro j A B z hz
    have h1 : Tendsto (fun N => f j A B z + ∑ i ∈ Finset.range N, D j i A B z) atTop
        (𝓝 (f j A B z + T j A B z)) := ((hunif j A B).tendsto_at hz).const_add _
    have h2 : Tendsto (fun N => f (N + j) A B z) atTop (𝓝 (f j A B z + T j A B z)) := by
      refine h1.congr fun N => ?_
      rw [add_comm N j, htele]
    exact ((Filter.tendsto_add_atTop_iff_nat j).1 h2).limUnder_eq
  -- properties of the tail `T j`
  have hfs : ∀ m A B, ContDiffOn ℝ ∞ (f m A B) (PP a ρ (m + 1)) := fun m A B => (hf m).1.1 A B
  have hTzero : ∀ j A B, ¬(B = ∅ ∧ A.card = p) → ∀ z ∈ PP a ρ j, T j A B z = 0 := by
    intro j A B hc z hz
    have hw : A.card ≠ p ∨ B.card ≠ 1 - 1 := by
      by_contra hcon; push_neg at hcon
      exact hc ⟨Finset.card_eq_zero.1 hcon.2, hcon.1⟩
    have : ∀ i, D j i A B z = 0 := by
      intro i
      simp only [hD]
      rw [(hf (j + i + 1)).1.2 A B hw z (hsub j _ (by omega) hz),
        (hf (j + i)).1.2 A B hw z (hsub j _ (by omega) hz), sub_zero]
    simp [hT, this]
  have hThol : ∀ j A, IsHolomorphicOn (T j A ∅) (PP a ρ j) := by
    intro j A
    refine holo_limit (isOpen_polydisc _ _) (F := fun N z => ∑ i ∈ Finset.range N, D j i A ∅ z)
      (fun N z hz => ?_) (hunif j A ∅)
    set g : FormCoeffs n := fun A B y => f (j + N) A B y - f j A B y with hg
    have hU := isOpen_polydisc a (Rad ρ (j + 1))
    have hgs : ∀ A B, ContDiffOn ℝ ∞ (g A B) (PP a ρ (j + 1)) := fun A B =>
      ((hfs (j + N) A B).mono (hsub _ _ (by omega))).sub (hfs j A B)
    have hgcl : IsDbarClosed (PP a ρ (j + 1)) g := fun A B y hy => by
      rw [hg, dbar_sub hU (fun A B => (hfs (j + N) A B).mono (hsub _ _ (by omega))) (hfs j) hy,
        (hf (j + N)).2 A B y (hsub _ _ (by omega) hy), (hf j).2 A B y hy, sub_self]
    have hd := differentiableAt_of_closed0 hU hgs hgcl A (hsub j (j + 1) (by omega) hz)
    have heq : (fun z => ∑ i ∈ Finset.range N, D j i A ∅ z) = g A ∅ := by
      funext y; simp only [hg]; rw [htele j A ∅ N y]; ring
    rw [heq]; exact hd
  have hTs : ∀ j A B, ContDiffOn ℝ ∞ (T j A B) (PP a ρ j) := by
    intro j A B
    by_cases hc : B = ∅ ∧ A.card = p
    · obtain ⟨rfl, -⟩ := hc
      exact (holo_smooth (isOpen_polydisc _ _) (hThol j A)).1
    · exact contDiffOn_const.congr fun z hz => hTzero j A B hc z hz
  have hdT : ∀ j A C, ∀ z ∈ PP a ρ j, dbar (T j) A C z = 0 := by
    intro j A C z hz
    rw [dbar_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hc : C.erase k = ∅ ∧ A.card = p
    · rw [hc.1, (holo_smooth (isOpen_polydisc _ _) (hThol j A)).2 z hz k, mul_zero]
    · rw [wb_zero_of_eventually k (Filter.eventuallyEq_of_mem
        ((isOpen_polydisc _ _).mem_nhds hz) (hTzero j A _ hc)), mul_zero]
  refine ⟨fun j A B z => f j A B z + T j A B z, fun j => ⟨⟨fun A B =>
    ((hfs j A B).mono (hsub j (j + 1) (by omega))).add (hTs j A B), fun A B h z hz => ?_⟩,
    fun A B z hz => ?_⟩, om, fun j A B z hz => hlim j A B z hz⟩
  · have hc : ¬(B = ∅ ∧ A.card = p) := by
      rintro ⟨rfl, hA⟩; rcases h with h | h
      · exact h hA
      · exact h rfl
    simp only
    rw [(hf j).1.2 A B h z (hsub j (j + 1) (by omega) hz), hTzero j A B hc z hz, add_zero]
  · have hU := isOpen_polydisc a (Rad ρ j)
    rw [dbar_add hU (fun A B => (hfs j A B).mono (hsub j (j + 1) (by omega))) (hTs j) hz,
      (hf j).2 A B z (hsub j (j + 1) (by omega) hz), hdT j A B z hz, add_zero]

/-- Theorem 4.4.5. -/
theorem dolbeault_polydisc {n : ℕ} (Δ : Set (Fin n → ℂ)) (hΔ : IsPossiblyUnboundedPolydisc Δ)
    (p q : ℕ) (hq : 1 ≤ q) (η : FormCoeffs n) (hη : IsSmoothForm Δ p q η)
    (hclosed : IsDbarClosed Δ η) :
    ∃ om : FormCoeffs n, IsSmoothForm Δ p (q - 1) om ∧
      ∀ A B : Finset (Fin n), ∀ z ∈ Δ, dbar om A B z = η A B z := by
  obtain ⟨a, ρ, hρ, rfl⟩ := hΔ
  have hPΔ : ∀ j, PP a ρ j ⊆ {z | ∀ k, edist (z k) (a k) < ρ k} := polydisc_Rad_subset hρ a
  have hu : ∀ j, ∃ u, Good a ρ η p q j u := by
    intro j
    exact LeblSCV.Dolbeault.dolbeault_grothendieck a (Rad ρ (j + 1)) (Rad ρ (j + 1 + 1))
      (Rad_pos hρ (j + 1)) (Rad_lt_succ hρ (j + 1)) p q hq η (IsSmoothForm.mono' (hPΔ _) hη)
      (fun A B z hz => hclosed A B z (hPΔ _ hz))
  choose u hu using hu
  rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
  · obtain ⟨f, hf, hrel⟩ := exists_seq (Good a ρ η p 1)
      (fun j om om' => ∀ A B, ∀ z ∈ PP a ρ j, ‖om' A B z - om A B z‖ ≤ (1 / 2 : ℝ) ^ j)
      (u 0) (hu 0) (fun j om hom => step_one hρ a j (hu (j + 1)) hom)
    obtain ⟨F, hF, om, hom⟩ := limit_one hρ a f hf hrel
    exact ⟨om, conclude hρ a F hF om hom⟩
  · obtain ⟨f, hf, hrel⟩ := exists_seq (Good a ρ η p q)
      (fun j om om' => ∀ A B, ∀ z ∈ PP a ρ j, om' A B z = om A B z)
      (u 0) (hu 0) (fun j om hom => step_ge2 hρ a hq2 j (hu (j + 1)) hom)
    have hagree : ∀ j m, j ≤ m → ∀ A B, ∀ z ∈ PP a ρ j, f m A B z = f j A B z := by
      intro j m hjm
      induction m, hjm using Nat.le_induction with
      | base => intros; rfl
      | succ m hjm ih =>
        intro A B z hz
        rw [hrel m A B z (polydisc_Rad_mono hρ a hjm hz), ih A B z hz]
    classical
    let idx : (Fin n → ℂ) → ℕ := fun z => if h : ∃ j, z ∈ PP a ρ j then Nat.find h else 0
    refine ⟨fun A B z => f (idx z) A B z, conclude hρ a f (fun j => ⟨IsSmoothForm.mono'
      (polydisc_Rad_mono hρ a (by omega)) (hf j).1, fun A B z hz => (hf j).2 A B z
      (polydisc_Rad_mono hρ a (by omega) hz)⟩) _ ?_⟩
    intro j A B z hz
    have hex : ∃ j, z ∈ PP a ρ j := ⟨j, hz⟩
    have h1 : idx z = Nat.find hex := dif_pos hex
    have hle : Nat.find hex ≤ j := Nat.find_min' hex hz
    have hmem : z ∈ PP a ρ (Nat.find hex) := Nat.find_spec hex
    show f (idx z) A B z = f j A B z
    rw [h1, hagree _ j hle A B z hmem]

end DolbMain
end Part3


open LeblSCV.Dolbeault in
theorem solution {n : ℕ} (Δ : Set (Fin n → ℂ)) (hΔ : IsPossiblyUnboundedPolydisc Δ)
    (p q : ℕ) (hq : 1 ≤ q) (η : FormCoeffs n) (hη : IsSmoothForm Δ p q η)
    (hclosed : IsDbarClosed Δ η) :
    ∃ om : FormCoeffs n, IsSmoothForm Δ p (q - 1) om ∧
      ∀ A B : Finset (Fin n), ∀ z ∈ Δ, dbar om A B z = η A B z :=
  DolbMain.dolbeault_polydisc Δ hΔ p q hq η hη hclosed
