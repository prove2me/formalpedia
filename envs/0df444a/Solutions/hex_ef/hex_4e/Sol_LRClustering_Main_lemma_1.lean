-- Prove2me | solution 1 for LRClustering.Main.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:44:13.472138+00:00
-- url     : https://prove2.me/submissions/3c40c771-e606-4215-8f2d-8b14911dfee7

import Mathlib
import Definitions.hex_80.hex_19.Def_LRClustering_Main_GaussCauchy

set_option autoImplicit false
open scoped Topology

namespace LRClustering.Main
open MeasureTheory Complex

lemma inner_t (E α w : ℝ) (hα : 0 < α) :
    ∫ t : ℝ, Complex.exp (Complex.I * E * t) * (Real.exp (-(α * t ^ 2)) : ℂ) * Complex.exp (-(Complex.I * w * t))
      = ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * (Real.exp (-((w - E) ^ 2 / (4 * α))) : ℂ) := by
  have h := integral_cexp_quadratic (b := -(α:ℂ)) (by simpa using hα) (Complex.I * (E - w)) 0
  have e1 : ∀ t : ℝ, Complex.exp (Complex.I * E * t) * (Real.exp (-(α * t ^ 2)) : ℂ) * Complex.exp (-(Complex.I * w * t))
      = Complex.exp (-(α:ℂ) * t ^ 2 + Complex.I * (E - w) * t + 0) := by
    intro t
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [e1]
  rw [h]
  have : (Real.pi : ℂ) / -(-(α:ℂ)) = ((Real.pi / α : ℝ) : ℂ) := by push_cast; simp
  rw [this]
  have hp : 0 ≤ Real.pi / α := by positivity
  have hc : (((Real.pi / α : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_cpow hp, Real.sqrt_eq_rpow]
  rw [hc, Complex.ofReal_exp]
  congr 2
  push_cast
  have : (α:ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  field_simp
  linear_combination ((E:ℂ)^2 + (w:ℂ)^2 - 2*E*w) * Complex.I_sq


lemma identity (E α : ℝ) (hα : 0 < α) (z : ℂ) (hz : 0 < z.im) :
    gaussCauchyLimit E α z = (1 / (2 * Real.pi * Complex.I)) *
      ∫ t : ℝ, Complex.exp (Complex.I * E * t) * Real.exp (-(α * t ^ 2)) / ((t : ℂ) - z) := by
  set F : ℝ → ℝ → ℂ := fun t w => Complex.exp (Complex.I * E * t) * (Real.exp (-(α * t ^ 2)) : ℂ) *
      (Complex.I * Complex.exp ((Complex.I * (z - t)) * (w : ℂ))) with hF
  have step1 : ∀ t : ℝ, Complex.exp (Complex.I * E * t) * Real.exp (-(α * t ^ 2)) / ((t : ℂ) - z)
      = ∫ w in Set.Ioi (0:ℝ), F t w := by
    intro t
    have hre : (Complex.I * (z - t)).re < 0 := by simp; linarith
    have := integral_exp_mul_complex_Ioi hre 0
    simp only [hF]
    rw [integral_const_mul, integral_const_mul, this]
    have hne : (Complex.I * (z - t)) ≠ 0 := by
      intro h; rw [h] at hre; simp at hre
    have hne2 : (t:ℂ) - z ≠ 0 := by
      intro h
      have := congrArg Complex.im h; simp at this; linarith
    simp
    field_simp
    have h3 : (z - (t:ℂ)) ≠ 0 := fun h => hne2 (by linear_combination -h)
    rw [show ((t:ℂ) - z) = -(z - t) by ring, neg_div, div_self h3]; simp
  have hint : Integrable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
    have h1 : Integrable (fun t : ℝ => Real.exp (-(α * t ^ 2))) := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq hα
    have h2 : Integrable (fun w : ℝ => Real.exp (-(z.im * w))) (volume.restrict (Set.Ioi (0:ℝ))) := by
      have := integrableOn_exp_mul_Ioi (a := -z.im) (by linarith) 0
      exact this.congr_fun (fun w _ => by simp [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' (h1.mul_prod h2) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [hF, Function.uncurry]
      fun_prop
    · refine Filter.Eventually.of_forall (fun p => ?_)
      simp only [hF, Function.uncurry]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      simp
  have hswap := integral_integral_swap hint
  have hinner : ∀ w : ℝ, ∫ t : ℝ, F t w = (Complex.I * Complex.exp (Complex.I * w * z)) *
      (((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * (Real.exp (-((w - E) ^ 2 / (4 * α))) : ℂ)) := by
    intro w
    rw [← inner_t E α w hα, ← integral_const_mul]
    congr 1; funext t
    simp only [hF]
    have : Complex.exp (Complex.I * (z - t) * w) = Complex.exp (Complex.I * w * z) * Complex.exp (-(Complex.I * w * t)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  rw [show (∫ t : ℝ, Complex.exp (Complex.I * E * t) * Real.exp (-(α * t ^ 2)) / ((t : ℂ) - z))
      = ∫ t : ℝ, ∫ w in Set.Ioi (0:ℝ), F t w from by congr 1; funext t; exact step1 t, hswap]
  simp_rw [hinner]
  unfold gaussCauchyLimit
  have e : ∀ w : ℝ, (Complex.I * Complex.exp (Complex.I * w * z)) *
      (((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * (Real.exp (-((w - E) ^ 2 / (4 * α))) : ℂ)) =
      (Complex.I * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)) * (Complex.exp (Complex.I * w * z) * (Real.exp (-((w - E) ^ 2 / (4 * α))) : ℂ)) := by
    intro w; ring
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  have hs : Real.sqrt (Real.pi * α) ≠ 0 := by positivity
  have hs2 : Real.sqrt (Real.pi / α) * Real.sqrt α = Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]; field_simp
  have hs3 : Real.sqrt (Real.pi * α) = Real.sqrt Real.pi * Real.sqrt α := Real.sqrt_mul (by positivity) _
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  have hsa : Real.sqrt α ≠ 0 := by positivity
  rw [hs3]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * (Real.sqrt α : ℝ) = (Real.sqrt Real.pi : ℝ) := by exact_mod_cast hs2
  have h5 : ((Real.sqrt Real.pi : ℝ) : ℂ) * (Real.sqrt Real.pi : ℝ) = Real.pi := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hsp' : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp
  have hsa' : ((Real.sqrt α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsa
  push_cast
  field_simp
  linear_combination (-(((Real.sqrt Real.pi : ℝ) : ℂ))) * h4 - h5 + 0


lemma tail_bound (E α : ℝ) (hα : 0 < α) (z : ℂ) (hz : 0 < z.im) (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (hzc : ∀ t : ℝ, T ≤ |t| → c ≤ ‖(t : ℂ) - z‖) :
    ‖gaussCauchyLimit E α z - gaussCauchyTrunc E α T z‖ ≤
      (1 / (2 * Real.pi * c)) * ((∫ t : ℝ, Real.exp (-(α * t ^ 2))) - ∫ t in (-T)..T, Real.exp (-(α * t ^ 2))) := by
  set g : ℝ → ℂ := fun t => Complex.exp (Complex.I * E * t) * Real.exp (-(α * t ^ 2)) / ((t : ℂ) - z) with hg
  have hgn : ∀ t : ℝ, z.im ≤ ‖(t:ℂ) - z‖ := by
    intro t
    have := Complex.abs_im_le_norm ((t:ℂ) - z)
    simp at this
    rwa [abs_of_pos hz] at this
  have hG : Integrable (fun t : ℝ => Real.exp (-(α * t ^ 2))) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hα
  have hne : ∀ t : ℝ, (t:ℂ) - z ≠ 0 := by
    intro t h
    have := congrArg Complex.im h; simp at this; linarith
  have hgcont : Continuous g := by
    simp only [hg]
    refine Continuous.div (by fun_prop) (by fun_prop) hne
  have hgle : ∀ t : ℝ, ‖g t‖ ≤ Real.exp (-(α * t ^ 2)) / z.im := by
    intro t
    simp only [hg]
    rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    simp
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hz (hgn t)
  have hgint : Integrable g := by
    refine Integrable.mono' (hG.div_const z.im) hgcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hgle)
  have hTT : -T ≤ T := by linarith
  have hdiff : gaussCauchyLimit E α z - gaussCauchyTrunc E α T z =
      (1 / (2 * Real.pi * Complex.I)) * ∫ t in (Set.Ioc (-T) T)ᶜ, g t := by
    rw [identity E α hα z hz]
    unfold gaussCauchyTrunc
    have h1 := (integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hgint).symm
    show (1 / (2 * Real.pi * Complex.I)) * (∫ t : ℝ, g t) -
      (1 / (2 * Real.pi * Complex.I)) * (∫ t in (-T)..T, g t) = _
    rw [intervalIntegral.integral_of_le hTT, h1]
    ring
  have hS : ∀ t ∈ (Set.Ioc (-T) T)ᶜ, ‖g t‖ ≤ Real.exp (-(α * t ^ 2)) / c := by
    intro t ht
    have hT' : T ≤ |t| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · exact le_trans h.le (le_abs_self t)
    have := hzc t hT'
    simp only [hg]
    rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    simp
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc this
  have hint1 : ∫ t in (Set.Ioc (-T) T)ᶜ, Real.exp (-(α * t ^ 2)) =
      (∫ t : ℝ, Real.exp (-(α * t ^ 2))) - ∫ t in (-T)..T, Real.exp (-(α * t ^ 2)) := by
    rw [intervalIntegral.integral_of_le hTT, ← integral_add_compl measurableSet_Ioc hG]
    ring
  rw [hdiff, norm_mul]
  have hk : ‖(1 / (2 * (Real.pi:ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
    simp [Real.pi_pos.le, abs_of_pos Real.pi_pos]
  rw [hk]
  have hmain : ‖∫ t in (Set.Ioc (-T) T)ᶜ, g t‖ ≤ (1 / c) * ((∫ t : ℝ, Real.exp (-(α * t ^ 2))) - ∫ t in (-T)..T, Real.exp (-(α * t ^ 2))) := by
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, g t‖ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, Real.exp (-(α * t ^ 2)) / c := by
          refine norm_integral_le_of_norm_le ((hG.div_const c).integrableOn) ?_
          exact (ae_restrict_iff' measurableSet_Ioc.compl).2 (Filter.Eventually.of_forall hS)
      _ = _ := by
          rw [integral_div, hint1]; ring
  calc 1 / (2 * Real.pi) * ‖∫ t in (Set.Ioc (-T) T)ᶜ, g t‖ ≤ 1 / (2 * Real.pi) * ((1 / c) * _) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by field_simp


lemma unif (E α : ℝ) (hα : 0 < α) (s : Set ℂ) (c T0 : ℝ) (hc : 0 < c)
    (hs : ∀ z ∈ s, 0 < z.im ∧ ∀ t : ℝ, T0 ≤ |t| → c ≤ ‖(t : ℂ) - z‖) :
    TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop s := by
  have hG : Integrable (fun t : ℝ => Real.exp (-(α * t ^ 2))) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hα
  have hτ : Filter.Tendsto (fun T : ℝ => (∫ t : ℝ, Real.exp (-(α * t ^ 2))) -
      ∫ t in (-T)..T, Real.exp (-(α * t ^ 2))) Filter.atTop (𝓝 0) := by
    have := intervalIntegral_tendsto_integral hG Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
    have h2 := (tendsto_const_nhds (x := ∫ t : ℝ, Real.exp (-(α * t ^ 2)))).sub this
    simp only [id, sub_self] at h2
    exact h2
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hK : 0 < 1 / (2 * Real.pi * c) := by positivity
  have h1 := (hτ.eventually (gt_mem_nhds (show (0:ℝ) < δ / (1 / (2 * Real.pi * c)) by positivity)))
  filter_upwards [h1, Filter.eventually_gt_atTop (max T0 1)] with T hT hTgt z hz
  obtain ⟨hz1, hz2⟩ := hs z hz
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity : (0:ℝ) < 1) (le_trans (le_max_right _ _) hTgt.le)
  have hb := tail_bound E α hα z hz1 T c hT0 hc (fun t ht => hz2 t (le_trans (le_trans (le_max_left _ _) hTgt.le) ht))
  rw [dist_eq_norm]
  calc _ ≤ _ := hb
    _ < 1 / (2 * Real.pi * c) * (δ / (1 / (2 * Real.pi * c))) := mul_lt_mul_of_pos_left hT hK
    _ = δ := by field_simp

theorem lemma_1_aux (E α : ℝ) (hα : 0 < α) :
    (∀ z : ℂ, 0 < z.im →
      Filter.Tendsto (fun T : ℝ => gaussCauchyTrunc E α T z) Filter.atTop
        (𝓝 (gaussCauchyLimit E α z))) ∧
    (∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | 0 < z.im ∧ |z.re| ≤ R}) ∧
    (∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | ε ≤ z.im}) := by
  have hgn : ∀ (z : ℂ) (t : ℝ), |z.im| ≤ ‖(t:ℂ) - z‖ := by
    intro z t
    have := Complex.abs_im_le_norm ((t:ℂ) - z)
    simpa using this
  have iii : ∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | ε ≤ z.im} := by
    intro ε hε
    refine unif E α hα _ ε 0 hε ?_
    intro z hz
    have hz' : ε ≤ z.im := hz
    refine ⟨by linarith, fun t _ => ?_⟩
    have := hgn z t
    rw [abs_of_pos (by linarith)] at this
    linarith
  refine ⟨fun z hz => ?_, fun R hR => ?_, iii⟩
  · exact (iii z.im hz).tendsto_at (show z ∈ {w : ℂ | z.im ≤ w.im} by simp)
  · refine unif E α hα _ 1 (R + 1) one_pos ?_
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨hz1, fun t ht => ?_⟩
    have h1 : |(t:ℂ).re - z.re| ≤ ‖(t:ℂ) - z‖ := by
      have := Complex.abs_re_le_norm ((t:ℂ) - z)
      simpa using this
    have h2 : |t| - |z.re| ≤ |t - z.re| := by
      simpa using abs_sub_abs_le_abs_sub t z.re
    simp only [Complex.ofReal_re] at h1
    linarith

end LRClustering.Main

open LRClustering.Main in
theorem solution (E α : ℝ) (hα : 0 < α) :
    (∀ z : ℂ, 0 < z.im →
      Filter.Tendsto (fun T : ℝ => gaussCauchyTrunc E α T z) Filter.atTop
        (𝓝 (gaussCauchyLimit E α z))) ∧
    (∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | 0 < z.im ∧ |z.re| ≤ R}) ∧
    (∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | ε ≤ z.im}) :=
  lemma_1_aux E α hα
