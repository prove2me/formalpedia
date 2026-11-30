-- Prove2me | solution 1 for RoughSurfaceScattering.log_gauss_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T13:48:05.002708+00:00
-- url     : https://prove2.me/submissions/53277034-d7b9-4d55-be48-de7ad266fd0b

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Real Set



/-- `∫₀^∞ t^{-1/2} log t e^{-t} dt = Γ'(1/2) = -√π (γ + 2 log 2)` -/
lemma gamma_half_deriv_integral :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (Real.log t * Real.exp (-t)) =
      -((Real.sqrt π : ℝ) : ℂ) * (eulerMascheroniConstant + 2 * Real.log 2) := by
  have h1 := Complex.hasDerivAt_GammaIntegral (s := 1 / 2) (by norm_num)
  have h2 := Complex.hasDerivAt_Gamma_one_half
  have hev : Complex.GammaIntegral =ᶠ[𝓝 (1 / 2 : ℂ)] Complex.Gamma := by
    have : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 / 2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  rw [this, show Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_log (by norm_num)]; norm_num]

/-- `C₁ = ∫₀^∞ e^{-u²} log u du = -(√π/4)(γ + 2 log 2)` -/
lemma log_gauss_one :
    ∫ u : ℝ in Ioi 0, Real.exp (-u ^ 2) * Real.log u =
      -(Real.sqrt π / 4) * (eulerMascheroniConstant + 2 * Real.log 2) := by
  -- substitution `t = u²`
  set g : ℝ → ℝ := fun t => t ^ (-(1 / 2 : ℝ)) * (Real.log t * Real.exp (-t))
  have hsub := integral_comp_rpow_Ioi g (p := 2) two_ne_zero
  have hcongr : ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
      ∫ u in Ioi (0 : ℝ), 4 * (Real.exp (-u ^ 2) * Real.log u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    simp only [g, smul_eq_mul, abs_two]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le, Real.log_rpow hu0]
    push_cast
    rw [show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
    field_simp
    ring
  rw [hcongr, integral_const_mul] at hsub
  -- the right side is the real part of the Γ'(1/2) integral
  have hreal : ∫ t in Ioi (0 : ℝ), g t = -Real.sqrt π * (eulerMascheroniConstant + 2 * Real.log 2) := by
    have h := gamma_half_deriv_integral
    have hc : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((1 / 2 : ℂ) - 1) * (Real.log t * Real.exp (-t)) =
        ((g t : ℝ) : ℂ) := by
      intro t ht
      have ht0 : 0 < t := ht
      simp only [g]
      rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_complex_ofReal] at h
    exact_mod_cast h
  rw [hreal] at hsub
  linarith

lemma abs_log_le' (u : ℝ) (hu : 0 < u) : |Real.log u| ≤ 2 * (u ^ (-(1 / 2 : ℝ)) + u ^ (1 / 2 : ℝ)) := by
  have h1 : Real.log u ≤ u ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hu.le (by norm_num)
  have h2 : Real.log u⁻¹ ≤ u⁻¹ ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (inv_nonneg.mpr hu.le) (by norm_num)
  rw [Real.log_inv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at h2
  have p1 := Real.rpow_nonneg hu.le (-(1 / 2 : ℝ))
  have p2 := Real.rpow_nonneg hu.le (1 / 2 : ℝ)
  rw [abs_le]; constructor <;> linarith

/-- integrability of `e^{-c u²} log u` on `(0, ∞)` for `c > 0` -/
lemma integrable_gauss_log (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => Real.exp (-c * u ^ 2) * Real.log u) (Ioi 0) := by
  have hg := ((integrableOn_rpow_mul_exp_neg_mul_sq hc (s := -(1 / 2 : ℝ)) (by norm_num)).add
    (integrableOn_rpow_mul_exp_neg_mul_sq hc (s := (1 / 2 : ℝ)) (by norm_num))).const_mul 2
  refine hg.mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun u : ℝ => Real.exp (-c * u ^ 2)).aestronglyMeasurable).mul
      Real.measurable_log.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := abs_log_le' u hu0
    have he := Real.exp_pos (-c * u ^ 2)
    calc Real.exp (-c * u ^ 2) * |Real.log u| ≤
        Real.exp (-c * u ^ 2) * (2 * (u ^ (-(1 / 2 : ℝ)) + u ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left this he.le
      _ = _ := by simp only [Pi.add_apply]; ring

/-- the real case of the log-Gaussian integral -/
lemma log_gauss_real (b : ℝ) (hb : 0 < b) :
    ∫ u : ℝ in Ioi 0, Real.exp (-b * u ^ 2) * Real.log u =
      -(Real.sqrt π / (4 * Real.sqrt b)) * (eulerMascheroniConstant + Real.log (4 * b)) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  set g : ℝ → ℝ := fun t => Real.exp (-t ^ 2) * Real.log t -
    Real.log (Real.sqrt b) * Real.exp (-1 * t ^ 2)
  have hsub := integral_comp_mul_left_Ioi g 0 hsb
  rw [mul_zero] at hsub
  have hlhs : ∫ x in Ioi (0 : ℝ), g (Real.sqrt b * x) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-b * u ^ 2) * Real.log u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    simp only [g]
    rw [Real.log_mul hsb.ne' hu0.ne', mul_pow, Real.sq_sqrt hb.le]
    ring_nf
  have hrhs : ∫ t in Ioi (0 : ℝ), g t =
      -(Real.sqrt π / 4) * (eulerMascheroniConstant + 2 * Real.log 2) -
        Real.log (Real.sqrt b) * (Real.sqrt π / 2) := by
    simp only [g]
    rw [integral_sub, integral_const_mul, integral_gaussian_Ioi, div_one]
    · have := log_gauss_one
      simp only [neg_mul, one_mul] at this ⊢
      rw [this]
    · have := integrable_gauss_log 1 one_pos
      simp only [neg_mul, one_mul] at this
      exact this
    · exact (integrable_exp_neg_mul_sq one_pos).integrableOn.const_mul _
  rw [hlhs, hrhs, smul_eq_mul] at hsub
  rw [hsub, Real.log_sqrt hb.le, Real.log_mul (by norm_num) hb.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  field_simp
  ring

lemma norm_cexp_gsq (b : ℂ) (u : ℝ) :
    ‖Complex.exp (-b * (u : ℂ) ^ 2)‖ = Real.exp (-b.re * u ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  rw [show ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) by push_cast; ring, neg_mul, Complex.neg_re,
    Complex.re_mul_ofReal]; ring

/-- the right-hand side is holomorphic on the right half-plane -/
lemma rhs_differentiableOn :
    DifferentiableOn ℂ (fun b : ℂ => -((Real.sqrt π : ℂ) / (4 * b ^ (1 / 2 : ℂ))) *
      ((eulerMascheroniConstant : ℂ) + Complex.log (4 * b))) {b : ℂ | 0 < b.re} := by
  intro b hb
  have hb' : b ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hb)
  have h4b : 4 * b ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have : (4 * b).re = 4 * b.re := by simp
    rw [this]; linarith [show 0 < b.re from hb]
  have hsq : b ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hb')]; exact Complex.exp_ne_zero _
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (DifferentiableAt.neg (DifferentiableAt.div (differentiableAt_const _)
    ((differentiableAt_const _).mul (differentiableAt_id.cpow_const hb'))
    (mul_ne_zero (by norm_num) hsq))).mul ?_
  exact (differentiableAt_const _).add
    ((Complex.differentiableAt_log h4b).comp b ((differentiableAt_const _).mul differentiableAt_id))

/-- the left-hand side is holomorphic on the right half-plane -/
lemma lhs_differentiableOn :
    DifferentiableOn ℂ (fun b : ℂ => ∫ u : ℝ in Ioi 0, Complex.exp (-b * (u : ℂ) ^ 2) *
      (Real.log u : ℂ)) {b : ℂ | 0 < b.re} := by
  intro b0 hb0
  have hb0' : 0 < b0.re := hb0
  set ε := b0.re / 2 with hεdef
  have hε : 0 < ε := by positivity
  set F : ℂ → ℝ → ℂ := fun b u => Complex.exp (-b * (u : ℂ) ^ 2) * (Real.log u : ℂ)
  set F' : ℂ → ℝ → ℂ := fun b u => (-(u : ℂ) ^ 2) * Complex.exp (-b * (u : ℂ) ^ 2) * (Real.log u : ℂ)
  have hmeas : ∀ b, AEStronglyMeasurable (F b) (volume.restrict (Ioi 0)) := fun b =>
    ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-b * (u : ℂ) ^ 2)).aestronglyMeasurable).mul
      ((Complex.measurable_ofReal.comp Real.measurable_log).aestronglyMeasurable)
  have hmeas' : AEStronglyMeasurable (F' b0) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun u : ℝ => (-(u : ℂ) ^ 2) *
      Complex.exp (-b0 * (u : ℂ) ^ 2)).aestronglyMeasurable).mul
      ((Complex.measurable_ofReal.comp Real.measurable_log).aestronglyMeasurable)
  have hint : Integrable (F b0) (volume.restrict (Ioi 0)) := by
    refine (integrable_gauss_log b0.re hb0').norm.mono' (hmeas b0) ?_
    refine ae_of_all _ fun u => ?_
    simp only [F, norm_mul, norm_cexp_gsq, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact le_rfl
  set bnd : ℝ → ℝ := fun u => 2 * (u ^ (3 / 2 : ℝ) * Real.exp (-ε * u ^ 2) +
    u ^ (5 / 2 : ℝ) * Real.exp (-ε * u ^ 2))
  have hbnd : Integrable bnd (volume.restrict (Ioi 0)) :=
    ((integrableOn_rpow_mul_exp_neg_mul_sq hε (s := 3 / 2) (by norm_num)).add
      (integrableOn_rpow_mul_exp_neg_mul_sq hε (s := 5 / 2) (by norm_num))).const_mul 2
  have hball : Metric.ball b0 ε ∈ 𝓝 b0 := Metric.ball_mem_nhds b0 hε
  have hre : ∀ b ∈ Metric.ball b0 ε, ε ≤ b.re := fun b hb => by
    have h1 := Complex.abs_re_le_norm (b - b0)
    rw [Metric.mem_ball, dist_eq_norm] at hb
    rw [Complex.sub_re, abs_le] at h1
    linarith [h1.1]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := bnd) hball (Eventually.of_forall hmeas) hint hmeas' ?_ hbnd ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu b hb => ?_)
    have hu0 : 0 < u := hu
    simp only [F', norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_cexp_gsq, abs_of_pos hu0]
    have he : Real.exp (-b.re * u ^ 2) ≤ Real.exp (-ε * u ^ 2) := by
      apply Real.exp_le_exp.mpr; nlinarith [hre b hb, sq_nonneg u]
    have hl := abs_log_le' u hu0
    have e1 : u ^ 2 * u ^ (-(1 / 2 : ℝ)) = u ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]; norm_num
    have e2 : u ^ 2 * u ^ (1 / 2 : ℝ) = u ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]; norm_num
    calc u ^ 2 * Real.exp (-b.re * u ^ 2) * |Real.log u|
        ≤ u ^ 2 * Real.exp (-ε * u ^ 2) * (2 * (u ^ (-(1 / 2 : ℝ)) + u ^ (1 / 2 : ℝ))) := by
          gcongr
      _ = bnd u := by simp only [bnd]; rw [← e1, ← e2]; ring
  · refine ae_of_all _ fun u b _ => ?_
    have h1 : HasDerivAt (fun b : ℂ => -b * (u : ℂ) ^ 2) (-(u : ℂ) ^ 2) b := by
      simpa using ((hasDerivAt_id b).neg).mul_const ((u : ℂ) ^ 2)
    have := (h1.cexp).mul_const (Real.log u : ℂ)
    refine this.congr_deriv ?_
    simp only [F']; ring

theorem solution (b : ℂ) (hb : 0 < b.re) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-b * (u : ℂ) ^ 2) * (Real.log u : ℂ) =
      -((Real.sqrt Real.pi : ℂ) / (4 * b ^ (1 / 2 : ℂ))) *
        ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * b)) := by
  set U : Set ℂ := {b : ℂ | 0 < b.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hfa := lhs_differentiableOn.analyticOnNhd hUo
  have hga := rhs_differentiableOn.analyticOnNhd hUo
  have hU : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  -- agreement on the positive reals
  have hreal : ∀ r : ℝ, 0 < r →
      (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2) * (Real.log u : ℂ)) =
      -((Real.sqrt Real.pi : ℂ) / (4 * (r : ℂ) ^ (1 / 2 : ℂ))) *
        ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * (r : ℂ))) := by
    intro r hr
    have e1 : ∀ u : ℝ, Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2) * (Real.log u : ℂ) =
        ((Real.exp (-r * u ^ 2) * Real.log u : ℝ) : ℂ) := fun u => by
      push_cast; ring_nf
    simp only [e1]
    rw [integral_complex_ofReal, log_gauss_real r hr]
    have e2 : (r : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]; push_cast; ring_nf
    have e3 : Complex.log (4 * (r : ℂ)) = ((Real.log (4 * r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by positivity)]; push_cast; ring_nf
    rw [e2, e3]
    push_cast
    ring
  -- frequently equal near `1`
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) ^ 2) * (Real.log u : ℂ)) =
      -((Real.sqrt Real.pi : ℂ) / (4 * z ^ (1 / 2 : ℂ))) *
        ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * z)) := by
    have ht : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (𝓝 0) (𝓝 ((1 + 0 : ℝ) : ℂ)) :=
          ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have : (1 + t : ℝ) = 1 := by exact_mod_cast h
        have ht' : 0 < t := ht
        linarith
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact hreal (1 + t) (by linarith)
  exact hfa.eqOn_of_preconnected_of_frequently_eq hga hU h1U hfreq hb
